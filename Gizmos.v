Require Import Frap.Frap.

Set Implicit Arguments.

Record traversal {A : Set} := Traversal {
  entrance : A;
  exit : A
}.

Arguments traversal : clear implicits.

Notation traversal_seq A := (list (traversal A)).

Inductive replace {L : Set} (A B : list L) : list L -> list L -> Prop :=
| ReplaceDo :
    replace A B A B
| ReplaceCons : forall x X Y,
    replace A B X Y
    -> replace A B (x :: X) (x :: Y)
| ReplaceAppL : forall Z X Y,
    replace A B X Y
    -> replace A B (Z ++ X) (Z ++ Y)
| ReplaceAppR : forall Z X Y,
    replace A B X Y
    -> replace A B (X ++ Z) (Y ++ Z).

(* conditions for gadgethood *)
Definition prefix_closed {L} (T : list L -> Prop) : Prop := 
  forall (X Y: list L), 
  T (X ++ Y) -> T(X).

Definition transitive {L} (T : traversal_seq L -> Prop) : Prop := 
  forall (X Y: traversal_seq L) (a b c : L),
  replace [Traversal a b ; Traversal b c] [Traversal a c] X Y ->
  T X ->
  T Y.

Definition self_loops {L} (T : traversal_seq L -> Prop) : Prop := 
  forall (X Y: traversal_seq L) (a : L), 
  replace [] [Traversal a a] X Y ->
  T X ->
  T Y.

Definition non_empty {L} (T : traversal_seq L -> Prop) : Prop := 
  T nil.


Lemma replace2 : forall (L : Set) (A B : list L) (x1 x2 x3 : L) (xs : list L),
    replace A B [x1; x2] [x3]
    -> replace A B (x1 :: x2 :: xs) (x3 :: xs).
Proof.
  intros.
  apply ReplaceAppR with (X := [x1; x2]) (Y := [x3]).
  assumption.
Qed.

Hint Constructors replace : core.
Hint Resolve replace2 : core.
Hint Unfold prefix_closed transitive self_loops non_empty : core.

Record gizmo (locs : Set) : Type := Gizmo {
  legal :> traversal_seq locs -> Prop;
  Hpr : prefix_closed legal;
  Htr : transitive legal;
  Hsl : self_loops legal;
  Hne : non_empty legal
}.

Record locGizmo : Type := LocGizmo {
  locs : Set;
  l_gizmo :> gizmo locs
}.

Definition step {L} (T : traversal_seq L -> Prop) (t : traversal_seq L) (X : traversal_seq L) : Prop :=
  T (t ++ X).

Hint Unfold prefix_closed transitive self_loops non_empty step : core.

Lemma step_monotonic : forall {L : Set} (T T' : traversal_seq L -> Prop),
  (forall Y : traversal_seq L, T Y -> T' Y) ->
  forall (t X : traversal_seq L), step T t X -> step T' t X.
Proof.
  eauto.
Qed.

Lemma step_sl : forall {L : Set} (T : traversal_seq L -> Prop) t,
  self_loops T -> self_loops (step T t).
Proof.
  eauto.
Qed.

Lemma step_tr : forall {L : Set} (T : traversal_seq L -> Prop) t,
  transitive T -> transitive (step T t).
Proof.
  eauto.
Qed.

Lemma step_pr : forall {L : Set} (T : traversal_seq L -> Prop) t,
  prefix_closed T -> prefix_closed (step T t).
Proof.
  unfold prefix_closed; unfold step; simplify.
  rewrite app_assoc in *.
  eauto.
Qed.

Lemma step_ne : forall {L : Set} (T : traversal_seq L -> Prop) t,
  T t <-> non_empty (step T t).
Proof.
  unfold non_empty, step; simplify.
  rewrite app_nil_r.
  tauto.
Qed.

Definition traverse {L : Set} (g : gizmo L) (X : traversal_seq L) (p : g X) :=
  Gizmo (step_pr X (Hpr g)) (step_tr X (Htr g)) (step_sl X (Hsl g)) (proj1 (step_ne g X) p).

(* lift functions from locations to traversal sequences *)
Definition lift_traversal_seq {L L' : Set} (f : L -> L') : traversal_seq L -> traversal_seq L' :=
  map (fun x => match x with Traversal a b => Traversal (f a) (f b) end).

Lemma lift_id : forall (L : Set) (X : traversal_seq L),
  lift_traversal_seq id X = X.
Proof.
  induct X; simplify; trivial.
  cases a.
  f_equal.
  trivial.
Qed.

Hint Rewrite lift_id : core.

Lemma lift_compose : forall (L M N : Set) (f : L -> M) (g : M -> N) (X : traversal_seq L),
  lift_traversal_seq g (lift_traversal_seq f X) = lift_traversal_seq (fun a => g (f a)) X.
Proof.
  induct X; simplify; trivial.
  cases a. simplify.
  rewrite IHX.
  trivial. 
Qed.

Lemma lift_compose_id : forall {L L' : Set} (f : L -> L') (g : L' -> L),
  (forall x, g (f x) = x)
  -> forall (X : traversal_seq L), lift_traversal_seq g (lift_traversal_seq f X) = X.
Proof.  
  simplify.
  induct X; simplify; trivial.
  cases a.
  simplify.
  repeat rewrite H.
  f_equal.
  trivial.
Qed.

Lemma map_split : forall {L L'} X0 (f : L -> L') X Y,
  map f X0 = X ++ Y ->
  exists X' Y', map f X' = X /\ map f Y' = Y /\ X0 = X' ++ Y'.
Proof.
  induct X0; simplify.
  cases X; cases Y; try discriminate.
  do 2 exists [].
  easy.
  cases X; [cases Y | ..]; invert H.
  specialize (IHX0 f [] (map f X0)).
  propositional.
  first_order.
  exists []; exists (a :: X0).
  propositional; simplify; equality.
  specialize (IHX0 f X Y H2).   
  invert IHX0; invert H; propositional.
  exists (a :: x); exists x0.
  propositional; simplify; equality.
Qed.

Lemma lift_split : forall {L L' : Set} X0 (f : L -> L') X Y,
  lift_traversal_seq f X0 = X ++ Y ->
  exists X' Y', lift_traversal_seq f X' = X /\ lift_traversal_seq f Y' = Y /\ X0 = X' ++ Y'.
Proof.
  intros.
  apply map_split in H.
  first_order.
Qed.

Lemma lift_eq : forall {L L' : Set} (f f' : L -> L') X,
  (forall x, f x = f' x) ->
  lift_traversal_seq f X = lift_traversal_seq f' X.
Proof.
  intros.
  unfold lift_traversal_seq.
  erewrite map_ext.
  reflexivity.
  destruct a.
  f_equal; eauto.
Qed.

Lemma lift_replace : forall {L L' : Set} (f : L -> L') A B X Y,
  replace A B X Y ->
  replace (lift_traversal_seq f A) (lift_traversal_seq f B) (lift_traversal_seq f X) (lift_traversal_seq f Y).
Proof.
  induct 1; eauto.
  simplify; eauto.
  all: unfold lift_traversal_seq; repeat rewrite map_app; eauto.
Qed.

Lemma lift_app {L L' : Set} : forall (f : L -> L') X Y,
  lift_traversal_seq f (X++Y) = lift_traversal_seq f X ++ lift_traversal_seq f Y.
Proof.
  unfold lift_traversal_seq; eauto using map_app.
Qed.

Record isomorphism {L L' : Set} (g : gizmo L) (g' : gizmo L') := Isomorphism {
  f_iso : L -> L';
  f'_iso : L' -> L;
  H_iso_l : forall l : L, f'_iso (f_iso l) = l;
  H_iso_r : forall r : L', f_iso (f'_iso r) = r;
  H_iso_iff : forall (X : traversal_seq L), g' (lift_traversal_seq f_iso X) <-> g X
}.

Definition identical {L : Set} (g g' : gizmo L) := forall (X : traversal_seq L), g' X <-> g X.

Notation "x == y" := (isomorphism x y) (at level 70, no associativity).
Notation "x === y" := (identical x y) (at level 70, no associativity).

Hint Unfold identical : core.

Definition identical_isomorphic {L : Set} : forall (g g' : gizmo L),
  g === g' -> g == g'.
Proof.
  intros.
  apply Isomorphism with (f_iso := id) (f'_iso := id); try equality.
  intro. 
  rewrite lift_id; eauto.
Defined.

(* this is an equivalence relation *)
Definition isomorphic_refl {L : Set} : forall (g : gizmo L), g == g.
Proof.
  intro.
  apply Isomorphism with (f_iso := id)  (f'_iso := id); try equality.
  simplify; propositional.
Defined.

Definition isomorphic_symm {L M : Set} : forall (g : gizmo L) (h : gizmo M),
  g == h -> h == g.
Proof.
  intros.
  destruct H.
  eapply Isomorphism with (f_iso := f'_iso0) (f'_iso := f_iso0); try equality.
  simplify.
  rewrite <- H_iso_iff0.
  rewrite lift_compose_id; propositional.
Defined.

Definition isomorphic_trans {L M N : Set} : forall (g : gizmo L) (h : gizmo M) (i : gizmo N),
  g == h -> h == i -> g == i.
Proof.
  intros.
  invert H; invert H0. 
  apply Isomorphism with (f_iso := fun x => f_iso1 (f_iso0 x)) (f'_iso := fun x => f'_iso0 (f'_iso1 x));
  try equality.
  intro.
  rewrite <- lift_compose.
  rewrite H_iso_iff1, H_iso_iff0.
  propositional.
Defined.

Lemma identical_refl {L : Set} : forall (g : gizmo L), g === g.
Proof.
  unfold identical; propositional. 
Qed.

Lemma identical_symm {L : Set} : forall (g  h : gizmo L),
  g === h -> h === g.
Proof.
  unfold identical; propositional;
  apply H; assumption.
Qed.

Lemma identical_trans {L : Set} : forall (g h i : gizmo L),
  g === h -> h === i -> g === i.
Proof.
  unfold identical; propositional. 
  apply H; apply H0; assumption.
  apply H0; apply H; assumption.
Qed.

Lemma common_decomposition : forall {L} (A B C D : list L),
  A ++ B = C ++ D ->
  exists X, (A = C ++ X /\ X ++ B = D) \/ (A ++ X = C /\ B = X ++ D).
Proof.
  induct A; simplify.
  exists C; propositional.
  cases C.
  exists (a :: A); propositional.
  invert H.
  apply IHA in H2.
  invert H2.
  exists x; simplify.
  invert H; [left | right]; split; equality. 
Qed.

Lemma cons_app_1 : forall {L} (a : L) X,
  a :: X = [a] ++ X.
Proof.
  equality.
Qed.


(* closure under prefixes *)
Inductive prefix_closed_closure {L : Set} (T : traversal_seq L -> Prop) : traversal_seq L -> Prop :=
  | PrClosureExtends : forall X, T X -> prefix_closed_closure T X
  | PrClosurePrefix : forall X Y,
      prefix_closed_closure T (X ++ Y) ->
      prefix_closed_closure T X.

Hint Constructors prefix_closed_closure : core.

Lemma pr_closure_closed : forall {L} (T : traversal_seq L -> Prop),
  prefix_closed (prefix_closed_closure T).
Proof.
  eauto.
Qed.

Lemma pr_closure_minimal : forall {L : Set} X (T T' : traversal_seq L -> Prop),
  prefix_closed T' ->
  (forall Y, T Y -> T' Y) ->
  prefix_closed_closure T X -> T' X.
Proof.
  induct 1; eauto.
Qed.

Lemma pr_closure_monotonic : forall {L : Set} (X : traversal_seq L) (T T' : traversal_seq L -> Prop),
  (forall Y : traversal_seq L, T Y -> T' Y) ->
  prefix_closed_closure T X -> prefix_closed_closure T' X.
Proof.
  induct 1; eauto.
Qed.

(* closure under adding self-loops *)
Inductive self_loop_closure {L : Set} (T : traversal_seq L -> Prop) : traversal_seq L -> Prop :=
  | SLClosureExtends : forall X, T X -> self_loop_closure T X
  | SLClosureAddLoop : forall X Y a,
      replace [] [Traversal a a] X Y ->
      self_loop_closure T X ->
      self_loop_closure T Y.

Hint Constructors self_loop_closure : core.

Lemma sl_closure_closed : forall {L} (T : traversal_seq L -> Prop),
  self_loops (self_loop_closure T).
Proof.
  eauto.
Qed.

Lemma sl_closure_minimal : forall {L : Set} X (T T' : traversal_seq L -> Prop),
  self_loops T' ->
  (forall Y, T Y -> T' Y) ->
  self_loop_closure T X -> T' X.
Proof.
  induct 1; eauto.
Qed.

Lemma sl_closure_monotonic : forall {L : Set} (X : traversal_seq L) (T T' : traversal_seq L -> Prop),
  (forall Y : traversal_seq L, T Y -> T' Y) ->
  self_loop_closure T X -> self_loop_closure T' X.
Proof.
  induct 1; eauto.
Qed.

(* transitive closure *)
Inductive transitive_closure {L : Set} (T : traversal_seq L -> Prop) (X : traversal_seq L) : Prop :=
  | TrClosureExtends : T X -> transitive_closure T X
  | TrClosureContract : forall Y a b c,
    replace [Traversal a b ; Traversal b c] [Traversal a c] Y X ->
    transitive_closure T Y ->
    transitive_closure T X.

Hint Constructors transitive_closure : core.

Lemma tr_closure_closed : forall {L} (T : traversal_seq L -> Prop),
  transitive (transitive_closure T).
Proof.
  eauto.
Qed.

Lemma tr_closure_minimal : forall {L : Set} X (T T' : traversal_seq L -> Prop),
  transitive T' ->
  (forall Y, T Y -> T' Y) ->
  transitive_closure T X -> T' X.
Proof.
  induct 1; eauto.
Qed.

Lemma tr_closure_monotonic : forall {L : Set} (X : traversal_seq L) (T T' : traversal_seq L -> Prop),
  (forall Y : traversal_seq L, T Y -> T' Y) ->
  transitive_closure T X -> transitive_closure T' X.
Proof.
  induct 1; eauto.
Qed.

Lemma step_trcl : forall {L : Set} (X Y : traversal_seq L) T,
  transitive_closure (step T X) Y ->
  (step (transitive_closure T) X) Y.
Proof.
  induct 1; eauto.
Qed.

Lemma replace_decomp : forall L (A B X Y : traversal_seq L),
  replace A B X Y
  -> exists X1 X2, X = X1 ++ A ++ X2
                   /\ Y = X1 ++ B ++ X2.
Proof.
  induct 1; first_order; subst.

  exists nil, nil; simplify; repeat rewrite app_nil_r; eauto 6.
  
  exists (x :: x0); simplify; eauto 6.

  exists (Z ++ x), x0; repeat rewrite app_assoc; eauto 6.

  exists x, (x0 ++ Z);
    repeat rewrite app_comm_cons; repeat rewrite app_assoc; eauto 6.
Qed.

Lemma replace_empty : forall L (A X : traversal_seq L) b,
  ~ replace A [b] X [].
Proof.
  propositional.
  induct H;
  eapply IHreplace; eauto;
  cases Y; cases Z; try discriminate; trivial.
Qed.

Hint Rewrite <- app_assoc : core.
Hint Rewrite app_nil_r : core.


Hint Extern 2 (@eq (traversal_seq _) _ _) =>
  autorewrite with core; reflexivity : core.

Ltac decompose_list :=
  match goal with
  | [ H : _ :: _ = _ :: _ |- _ ] => invert H
  | [ H : _ :: _ = ?x ++ _ |- _ ] =>
    is_var x; cases x; simpl in H; subst
  | [ H : ?x ++ _ = _ :: _ |- _ ] =>
    is_var x; cases x; simpl in H; subst
  | [ H : _ ++ _ :: _ = _ ++ _ |- _ ] => apply common_decomposition in H; first_order; subst
  | [ H : _ ++ _ = _ ++ _ :: _ |- _ ] => apply common_decomposition in H; first_order; subst
  end.

(* sketchy tactic to solve trivial goals of the form (replace _ [x] _ _)*)
(* input as 'b' what 'x' is supposed to be *)
(* probably only works if x has existential variables so it doesn't rewrite too soon *)
(* but idk how to control rewrites enough to fix that *)
(* this only works when the second argument of 'replace' is a singleton, which is always true for me so far *)
Ltac replacement b := 
  match goal with
  | [ |- replace _ _ _ _ ] => 
    match goal with
    | [ |- context[b :: ?x ]] => rewrite (cons_app_1 b x)
    end;
    repeat match goal with 
    | [ |- context[?x :: ?y ++ [b] ++ _] ] => repeat rewrite (app_comm_cons y)
    | [ |- context[?x ++ ?y ++ [b] ++ _] ] => repeat rewrite (app_assoc x)
    | [ |- context[_ ++ ?a :: ?b :: ?x] ] => replace (a :: b :: x) with ([a; b] ++ x) by equality
    | [ |- replace _ _ (?a :: ?b :: ?x) _ ] => replace (a :: b :: x) with ([a; b] ++ x) by equality
    end;
    try match goal with
    | [ |- replace [] _ _ (?x ++ [b] ++ ?y) ] => replace (x ++ y) with (x ++ [] ++ y) by equality
    | [ |- replace [] _ _ ([b] ++ ?y) ] => replace y with ([] ++ y) by equality
    end;
    eauto
  | [ |- _ ] => trivial
  end.

Lemma trcl_split {L : Set} : forall (X Y : traversal_seq L) T,
  transitive_closure T (X ++ Y) <->
  exists (X' Y' : traversal_seq L), T (X' ++ Y')
  /\ transitive_closure (fun Z => Z = X') X
  /\ transitive_closure (fun Z => Z = Y') Y.
Proof.
  propositional.
  induct H.
  exists X, Y; eauto.
  apply replace_decomp in H; first_order; subst.
  apply common_decomposition in H1; first_order; subst.
  cases x1; [ cases Y; try discriminate | .. ]; invert H1.
  
  specialize (IHtransitive_closure x ([Traversal a b; Traversal b c] ++ x0)); simplify; first_order.
  exists x1, x2; propositional.
  eapply TrClosureContract; [ .. | eassumption ].
  eauto.
  
  specialize (IHtransitive_closure (x ++ [Traversal a b; Traversal b c] ++ x1) Y); simplify; first_order.
  exists x0, x2; propositional.
  eapply TrClosureContract; [ .. | eassumption ].
  eauto.
  
  specialize (IHtransitive_closure X (x1 ++ [Traversal a b; Traversal b c] ++ x0)); simplify; first_order.
  exists x, x2; propositional.
  eapply TrClosureContract; [ .. | eassumption ].
  eauto.

  first_order.
  induct H0; subst.
  induct H1; subst.
  all: eauto.
Qed.

Lemma trcl_witness {L} : forall (T : traversal_seq L -> Prop) X,
  transitive_closure T X ->
  exists Y, T Y /\
  transitive_closure (fun z => z=Y) X.
Proof.
  induct 1.
  exists X; eauto.
  invert IHtransitive_closure.
  exists x; propositional.
  eapply TrClosureContract; eassumption.
Qed.

(* closures preserve other properties *)

Lemma tr_closure_preserves_sl' : forall {L} (T : traversal_seq L -> Prop), self_loops T ->
  forall X, transitive_closure T X ->
  forall Y a, replace [] [Traversal a a] X Y -> transitive_closure T Y.
Proof. 
  induct 1; eauto.
  intros.
  apply replace_decomp in H0; apply replace_decomp in H2; first_order; subst; simplify.
(* questions: 
  1: I seem to need this lemma because the order of quantifiers is wrong in tr_closure_preserves_sl for the induction. Is there a better way to do this?
  2: Can I automate it better?
*)
  repeat decompose_list; simplify;
  eapply TrClosureContract;
  replacement(Traversal a c);
  simplify;
  eapply IHtransitive_closure;
  replacement (Traversal a0 a0).
Qed.


Lemma tr_closure_preserves_sl : forall {L : Set} (T : traversal_seq L -> Prop),
  self_loops T -> self_loops (transitive_closure T).
Proof.
  eauto using tr_closure_preserves_sl'.
Qed.

Lemma tr_closure_preserves_pr : forall {L : Set} (T : traversal_seq L -> Prop),
  prefix_closed T -> prefix_closed (transitive_closure T).
Proof.
  unfold prefix_closed; induct 1; eauto.
  
  apply replace_decomp in H1; first_order; subst; simplify.
  repeat decompose_list; eauto.
  eapply TrClosureContract;
  replacement (Traversal a c);
  eauto.
Qed.

Lemma sl_closure_preserves_tr' : forall {L} (T : traversal_seq L -> Prop), transitive T ->
  forall X, self_loop_closure T X ->
  forall Y a b c, replace [Traversal a b ; Traversal b c] [Traversal a c] X Y -> self_loop_closure T Y.
Proof. 
  induct 1; eauto.
  intros.
  apply replace_decomp in H0; apply replace_decomp in H2; first_order; subst; simplify.
  repeat decompose_list; simplify; eauto;
  eapply SLClosureAddLoop;
  replacement (Traversal a a);
  eapply IHself_loop_closure;
  simplify;
  replacement (Traversal a0 c).
Qed.

Lemma sl_closure_preserves_tr : forall {L : Set} (T : traversal_seq L -> Prop),
  transitive T -> transitive (self_loop_closure T).
Proof.
  eauto using sl_closure_preserves_tr'.
Qed.

Lemma sl_closure_preserves_pr : forall {L : Set} (T : traversal_seq L -> Prop),
  prefix_closed T -> prefix_closed (self_loop_closure T).
Proof.
  unfold prefix_closed; induct 1; eauto.
  
  apply replace_decomp in H1; first_order; subst; simplify.
  repeat decompose_list; eauto.
  eapply SLClosureAddLoop;
  replacement (Traversal a a);
  eauto.
Qed.

Lemma pr_closure_preserves_tr' : forall {L} (T : traversal_seq L -> Prop), transitive T ->
  forall X, prefix_closed_closure T X ->
  forall Y a b c, replace [Traversal a b ; Traversal b c] [Traversal a c] X Y -> prefix_closed_closure T Y.
Proof. 
  induct 1; eauto.
Qed.

Lemma pr_closure_preserves_tr : forall {L : Set} (T : traversal_seq L -> Prop),
  transitive T -> transitive (prefix_closed_closure T).
Proof.
  eauto using pr_closure_preserves_tr'.
Qed.

Lemma pr_closure_preserves_sl' : forall {L} (T : traversal_seq L -> Prop), self_loops T ->
  forall X, prefix_closed_closure T X ->
  forall Y a, replace [] [Traversal a a] X Y -> prefix_closed_closure T Y.
Proof. 
  induct 1; eauto.
Qed.

Lemma pr_closure_preserves_sl : forall {L : Set} (T : traversal_seq L -> Prop),
  self_loops T -> self_loops (prefix_closed_closure T).
Proof.
  eauto using pr_closure_preserves_sl'.
Qed.

Hint Resolve tr_closure_preserves_sl tr_closure_preserves_pr sl_closure_preserves_tr sl_closure_preserves_pr pr_closure_preserves_tr pr_closure_preserves_sl : core.

Lemma trcl_slcl_comm : forall {L : Set} (T : traversal_seq L -> Prop),
  forall X : traversal_seq L,
  transitive_closure (self_loop_closure T) X <-> self_loop_closure (transitive_closure T) X.
Proof.
  split;
  simplify.
  - eapply tr_closure_minimal; eauto.
    eapply tr_closure_monotonic;
      [intros; eapply sl_closure_monotonic;
        [intros; apply TrClosureExtends | ..] | ..]; eauto.
    
  - eapply sl_closure_minimal; eauto.
    eapply sl_closure_monotonic;
      [intros; eapply tr_closure_monotonic;
        [intros; apply SLClosureExtends | ..] | ..]; eauto.
Qed.

(* indiscrete (i.e. maximally-connected) gadget with locations S *)
Definition indiscrete_on (S : Set) : gizmo S.
Proof.
  eapply Gizmo with (locs := S) (legal := fun _ => True); easy.
Defined.

Example wire := indiscrete_on (Fin.t 2).

Lemma indiscrete_legal : forall S X, indiscrete_on S X.
Proof. easy. Qed.

Definition indiscrete_refl : forall (S : Set) X,
  indiscrete_on S == traverse (indiscrete_on S) X (indiscrete_legal X).
Proof.
  intros.
  simplify.
  apply Isomorphism with (f_iso := id) (f'_iso := id);
  equality.
Defined.

Definition minimal_gadget_with {L : Set} (T : traversal_seq L -> Prop) : gizmo L.
Proof.
  apply Gizmo with (legal := prefix_closed_closure (self_loop_closure (transitive_closure (fun x => T x \/ x = []))));
  unfold non_empty; eauto.
Defined.

(* discrete (i.e. minimally-connected) gadget with locations S *)
Definition discrete_on (S : Set) : gizmo S := minimal_gadget_with (fun x : traversal_seq S => False).

Definition discrete_refl : forall (S : Set) X,
  indiscrete_on S == traverse (indiscrete_on S) X (indiscrete_legal X).
Proof.
  intros.
  apply Isomorphism with (f_iso := id) (f'_iso := id);
  equality.
Defined.

Definition unique_1_loc_gizmo {L L' : Set} : forall (g : gizmo L) (g' : gizmo L') (x : L) (y : L'),
  (forall x', x' = x) ->
  (forall y', y' = y) ->
  g == g'.
Proof.
  intros.
  apply Isomorphism with (f_iso := fun _ => y) (f'_iso := fun _ => x); try equality.
  propositional; clear H1; induct X;
  try apply Hne;
  destruct a.
  rewrite (H entrance0), (H exit0).
  eapply Hsl; eauto.
  rewrite (cons_app_1 _ X).
  replace X with ([] ++ X) by equality.
  eauto.
  
  eapply Hsl; simplify; eauto.
  rewrite (cons_app_1 _ (lift_traversal_seq _ X)).
  replace (lift_traversal_seq (fun _ : L => y) X) with ([] ++ (lift_traversal_seq (fun _ : L => y) X)) by equality; eauto.
Defined.