Require Import Frap.Frap.

Set Implicit Arguments.

Record traversal {A : Set} := Traversal {
  entrance : A;
  exit : A
}.

Arguments traversal : clear implicits.

Definition traversal_seq A := list (traversal A).

(* conditions for gadgethood *)
Definition prefix_closed {L} (T : list L -> Prop) : Prop := 
  forall (X Y: list L), 
  T (X ++ Y) -> T(X).

Definition transitive {L} (T : traversal_seq L -> Prop) : Prop := 
  forall (X Y: traversal_seq L) (a b c : L), 
  T (X ++ (Traversal a b) :: (Traversal b c) :: Y) 
  -> T (X ++ (Traversal a c) :: Y).

Definition self_loops {L} (T : traversal_seq L -> Prop) : Prop := 
  forall (X Y: traversal_seq L) (a : L), 
  T (X ++ Y) -> T (X ++ (Traversal a a) :: Y).

Definition non_empty {L} (T : traversal_seq L -> Prop) : Prop := 
  T nil.

Hint Unfold prefix_closed transitive self_loops non_empty : core.

Record state : Type := State {
  locs :> Set;
  legal :> traversal_seq locs -> Prop;
  Hpr : prefix_closed legal;
  Htr : transitive legal;
  Hsl : self_loops legal;
  Hne : non_empty legal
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
  unfold self_loops, step.
  intros.
  rewrite app_assoc in *.
  eapply H, H0.
Qed.

Lemma step_tr : forall {L : Set} (T : traversal_seq L -> Prop) t,
  transitive T -> transitive (step T t).
Proof.
  unfold transitive, step.
  intros.
  rewrite app_assoc in *.
  eapply H, H0.
Qed.

Lemma step_pr : forall {L : Set} (T : traversal_seq L -> Prop) t,
  prefix_closed T -> prefix_closed (step T t).
Proof.
  unfold prefix_closed; unfold step; simplify.
  rewrite app_assoc in *.
  eapply H, H0.
Qed.

Lemma step_ne : forall {L : Set} (T : traversal_seq L -> Prop) t,
  T t <-> non_empty (step T t).
Proof.
  unfold non_empty, step; simplify.
  rewrite app_nil_r.
  tauto.
Qed.

Definition traverse (g : state) (X : traversal_seq g) (p : g X) :=
  State (step_pr X (Hpr g)) (step_tr X (Htr g)) (step_sl X (Hsl g)) (proj1 (step_ne g X) p).

(* lift functions from locations to traversal sequences *)
Definition lift_traversal_seq {L L' : Set} (f : L -> L') : traversal_seq L -> traversal_seq L' :=
  map (fun x => match x with Traversal a b => Traversal (f a) (f b) end).

Lemma lift_id : forall (L : Set) (X : traversal_seq L),
  lift_traversal_seq (fun a => a) X = X.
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

Lemma lift_split : forall {L L' : Set} X0 (f : L -> L') X Y,
  lift_traversal_seq f X0 = X ++ Y ->
  exists X' Y', lift_traversal_seq f X' = X /\ lift_traversal_seq f Y' = Y /\ X0 = X' ++ Y'.
Proof.
  induct X0; simplify.
  cases X; cases Y; try discriminate.
  do 2 exists [].
  easy.
  destruct a.
  cases X; [cases Y | ..]; invert H.
  specialize (IHX0 f [] (lift_traversal_seq f X0)).
  propositional.
  invert H; invert H0; propositional.
  exists []; exists (Traversal entrance0 exit0 :: x0).
  propositional; simplify;
  cases x; simplify; try (destruct t; discriminate); subst; equality.
  specialize (IHX0 f X Y H2).   
  invert IHX0; invert H; propositional.
  exists (Traversal entrance0 exit0 :: x); exists x0.
  propositional; simplify; equality.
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

Inductive isomorphic_by (g g' : state) f f' : Prop :=
  | Isomorphism :
    (forall (l : g), f' (f l) = l) ->
    (forall (l' : g'), f (f' l') = l') ->
    (forall (X : traversal_seq g), legal g' (lift_traversal_seq f X) <-> legal g X) ->
    isomorphic_by g g' f f'
.

Hint Constructors isomorphic_by : core.

Definition isomorphic (g g' : state) : Prop := exists f f', isomorphic_by g g' f f'.

Notation "x == y" := (isomorphic x y) (at level 70, no associativity).

(* this is an equivalence relation *)
Lemma isomorphic_refl : forall g : state, g == g.
Proof.
  intro.
  exists (fun x => x), (fun x => x); apply Isomorphism; trivial.
  propositional; rewrite lift_id in *; assumption.
Qed.

Lemma isomorphic_symm : forall (g h : state),
  g == h -> h == g.
Proof.
  simplify.
  invert H; invert H0; invert H.
  exists x0, x.
  apply Isomorphism; trivial.
  simplify; propositional.
  erewrite <- lift_compose_id by eassumption.
  rewrite H2.
  assumption.
  rewrite <- H2.
  rewrite lift_compose_id; assumption.
Qed.

Lemma isomorphic_trans : forall (g h i : state),
  g == h -> h == i -> g == i.
Proof.
  intros.
  invert H; invert H0; invert H; invert H1; invert H; invert H0.
  exists (fun s => x0 (x s)), (fun s => x2 (x1 s)).
  apply Isomorphism; try equality.
  propositional.
  apply H3; apply H5.
  rewrite lift_compose.
  assumption.
  rewrite <- lift_compose.
  apply H5; apply H3.
  assumption.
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
  | SLClosureAddLoop : forall X Y a, self_loop_closure T (X ++ Y) -> self_loop_closure T (X ++ Traversal a a :: Y)
.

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
Inductive transitive_closure {L : Set} (T : traversal_seq L -> Prop) : traversal_seq L -> Prop :=
  | TrClosureExtends : forall X, T X -> transitive_closure T X
  | TrClosureContract : forall X Y a b c,
      transitive_closure T (X ++ Traversal a b :: Traversal b c :: Y) ->
      transitive_closure T (X ++ Traversal a c :: Y).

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

(* closures preserve other properties *)

Lemma tr_closure_preserves_sl : forall {L : Set} (T : traversal_seq L -> Prop),
  self_loops T -> self_loops (transitive_closure T).
Proof.
  unfold self_loops. 
  
  induct 1; eauto.
  apply common_decomposition in x.
  invert x; propositional; subst.
  rewrite app_comm_cons, app_assoc.
  apply TrClosureContract with (b0 := b).
  rewrite <- app_assoc, <- app_comm_cons.
  apply H2.
  rewrite app_assoc; trivial.
  
  cases x0; [cases Y; [discriminate | ..] | ..]; invert H3.
  rewrite cons_app_1, app_assoc.
  apply TrClosureContract with (b0 := b).
  rewrite <- app_assoc, app_nil_r.
  apply H2; trivial.
  
  rewrite <- app_assoc, <- app_comm_cons.
  apply TrClosureContract with (b0 := b).
  rewrite app_comm_cons, app_comm_cons, app_assoc.
  apply H2.
  rewrite <- app_assoc; trivial.
Qed.

Lemma tr_closure_preserves_pr : forall {L : Set} (T : traversal_seq L -> Prop),
  prefix_closed T -> prefix_closed (transitive_closure T).
Proof.
  unfold prefix_closed.
  induct 1; eauto.
  apply common_decomposition in x. 
  invert x; propositional; subst.
  eapply H2.
  rewrite <- app_assoc; trivial.
  cases x0; [cases Y; [discriminate | ..] | ..]; invert H3.
  rewrite app_nil_r.
  eapply H2; trivial.
  apply TrClosureContract with (b0 := b).
  eapply H2.
  rewrite <- app_assoc, app_comm_cons.
  reflexivity.
Qed.

Lemma sl_closure_preserves_tr : forall {L : Set} (T : traversal_seq L -> Prop),
  transitive T -> transitive (self_loop_closure T).
Proof.
  unfold transitive.
  induct 1; eauto.
  apply common_decomposition in x.
  invert x; propositional; subst.
  cases x0; [invert H3 | cases x0; invert H3].
  rewrite app_nil_r in H0; assumption.
  rewrite <- app_assoc, <- cons_app_1 in H0; assumption.
  rewrite app_comm_cons, app_assoc.
  apply SLClosureAddLoop.
  rewrite <- app_assoc, <- app_comm_cons.
  eapply H2.
  rewrite <- app_assoc, app_comm_cons, app_comm_cons; trivial.
  cases x0; invert H3.
  rewrite app_nil_r; assumption.
  rewrite <- app_assoc, <- app_comm_cons.
  apply SLClosureAddLoop.
  rewrite app_assoc.
  eapply H2.
  rewrite app_assoc; trivial.
Qed.

Lemma sl_closure_preserves_pr : forall {L : Set} (T : traversal_seq L -> Prop),
  prefix_closed T -> prefix_closed (self_loop_closure T).
Proof.
  unfold prefix_closed.
  induct 1; eauto.
  apply common_decomposition in x. 
  invert x; propositional; subst.
  eapply H2.
  rewrite <- app_assoc; trivial.
  cases x0; [cases Y; [discriminate | ..] | ..]; invert H3.
  rewrite app_nil_r.
  eapply H2; trivial.
  apply SLClosureAddLoop.
  eapply H2.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma pr_closure_preserves_tr : forall {L : Set} (T : traversal_seq L -> Prop),
  transitive T -> transitive (prefix_closed_closure T).
Proof.
  unfold transitive.
  induct 1; eauto.
  propositional.
  apply PrClosurePrefix with (Y1 := Y0).
  rewrite <- app_assoc, <- app_comm_cons.
  apply H1 with (b0 := b).
  rewrite app_comm_cons, app_comm_cons, app_assoc.
  reflexivity.
Qed.

Lemma pr_closure_preserves_sl : forall {L : Set} (T : traversal_seq L -> Prop),
  self_loops T -> self_loops (prefix_closed_closure T).
Proof.
  unfold self_loops.
  induct 1; eauto.
  propositional.
  apply PrClosurePrefix with (Y1 := Y0).
  rewrite <- app_assoc, <- app_comm_cons.
  apply H1.
  rewrite app_assoc.
  reflexivity.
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

(* type with n elements *)
Inductive t : nat -> Set :=
  | F1 : forall {n}, t (S n)  
  | FS : forall {n}, t n -> t (S n).

(* indiscrete (i.e. maximally-connected) gadget with locations S *)
Definition indiscrete (S : Set) : state.
Proof.
  eapply State with (locs := S) (legal := fun _ => True); easy.
Defined.

Example wire := indiscrete (t 2).

Lemma indiscrete_legal : forall S X, indiscrete S X.
Proof. easy. Qed.

Lemma indiscrete_refl : forall (S : Set) X,
  indiscrete S == traverse (indiscrete S) X (indiscrete_legal X).
Proof.
  intros.
  exists
    (fun x : indiscrete S => x : traverse (indiscrete S) X (indiscrete_legal X)),
    (fun x : traverse (indiscrete S) X (indiscrete_legal X) => x : indiscrete S).
  constructor; easy.
Qed.

Definition minimal_gadget_with {L : Set} (T : traversal_seq L -> Prop) : state.
Proof.
  apply State with (legal := prefix_closed_closure (self_loop_closure (transitive_closure (fun x => T x \/ x = []))));
  unfold non_empty; eauto.
Defined.

(* discrete (i.e. minimally-connected) gadget with locations S *)
Definition discrete (S : Set) : state := minimal_gadget_with (fun x : traversal_seq S => False).

Lemma discrete_refl : forall (S : Set) X,
  indiscrete S == traverse (indiscrete S) X (indiscrete_legal X).
Proof.
  intros.
  exists
    (fun x : indiscrete S => x : traverse (indiscrete S) X (indiscrete_legal X)),
    (fun x : traverse (indiscrete S) X (indiscrete_legal X) => x : indiscrete S).
  constructor; easy.
Qed.

Lemma unique_1_loc_state : forall (g g' : state),
  (exists x : g, forall x', x' = x) ->
  (exists y : g', forall y', y' = y) ->
  g == g'.
Proof.
  intros.
  invert H; invert H0; destruct g,g'; simplify.
  exists (fun _ => x0), (fun _ => x).
  constructor; eauto.
  propositional; clear H0.
  all: induct X; [eauto | destruct a; simplify].
  rewrite (H1 entrance0), (H1 exit0).
  apply Hsl0 with (X := []); simplify.
  eapply IHX; eauto.
  apply Hsl1 with (X := []); simplify.
  eapply IHX; eauto.
Qed.
