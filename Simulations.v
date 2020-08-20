Require Import Frap.Frap Gadgets.

Definition inl_t {L L' : Set} (X : traversal L) : traversal (L + L') :=
  match X with
  | Traversal a b => Traversal (inl a) (inl b)
  end.

Definition inr_t {L L' : Set} (X : traversal L') : traversal (L + L') :=
  match X with
  | Traversal a b => Traversal (inr a) (inr b)
  end.

Inductive interleaving {S S' : Set} (X : traversal_seq S) (Y : traversal_seq S') (Z : traversal_seq (S+S')) : Prop :=
  | InterleavingEmpty : X = [] -> Y = [] -> Z = [] -> interleaving X Y Z
  | InterleavingStepL : forall X' Z' a,
      interleaving X' Y Z' -> X = a :: X' -> Z = inl_t a :: Z' ->
      interleaving X Y Z
  | InterleavingStepR : forall Y' Z' a,
      interleaving X Y' Z' -> Y = a :: Y' -> Z = inr_t a :: Z' ->
      interleaving X Y Z.

(* interleave traversal sequences from two sets, for tensor products *)
Inductive interleave {L L' : Set} (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) : traversal_seq (L+L') -> Prop :=
  | InterleaveWitness : forall X Y Z, T X -> T' Y ->
      interleaving X Y Z ->
      interleave T T' Z
.

Hint Constructors interleave : core.

Lemma inr_t' {L L' : Set} : forall a b,
  Traversal (inr a : L+L') (inr b) = inr_t (Traversal a b).
Proof. easy. Qed.

Lemma inl_t' {L L' : Set} : forall a b,
  Traversal (inl a : L+L') (inl b) = inl_t (Traversal a b).
Proof. easy. Qed.

Ltac interleave_simp :=
  match goal with
  (* don't split *)
  | [ a : traversal _ |- _ ] => destruct a; simplify
  | [ H : inl _ = inl _ |- _ ] => invert H
  | [ H : inr _ = inr _ |- _ ] => invert H
  | [ H : Traversal _ _ = Traversal _ _ |- _ ] => invert H
  | [ H : interleave _ _ _ |- _ ] => invert H
  | [ H : _ :: _ = _ :: _ |- _ ] => invert H
  | [ |- interleaving _ _ (?t :: _) ] =>
    match t with
    | Traversal (inl ?a) (inl ?b) => repeat rewrite inl_t'; eapply InterleavingStepL
    | Traversal (inr ?a) (inr ?b) => repeat rewrite inr_t'; eapply InterleavingStepR
    end
  | [ H : transitive_closure _ [] |- _ ] => invert H
  | [ H : replace _ _ _ [] |- _ ] => apply replace_empty in H; contradiction
  | [ H : lift_traversal_seq _ ?x = [] |- _ ] => cases x; try discriminate; clear H
  (* can split *)
  | [ |- interleaving _ _ [] ] => apply InterleavingEmpty
  | [ H : interleaving _ _ [] |- _ ] => invert H; try discriminate
  | [ H : interleaving _ _ (_ :: _) |- _ ] => invert H; try discriminate
  | [ l : _+_ |- _ ] => cases l; try discriminate
  end; subst; try discriminate.

Ltac interleave_helper :=
  repeat (repeat interleave_simp;
    try match goal with
    | [ |- interleave _ _ [] ] => eapply (InterleaveWitness _ _ [] [])
    | [ |- interleave _ _ _ ] => eapply InterleaveWitness; eauto
    end; 
    simplify; subst; try discriminate; eauto).

Lemma interleave_step_l {L L' : Set} : forall X (Y : traversal_seq (L+L')) T T',
  step (interleave T T') (lift_traversal_seq inl X) Y <-> interleave (step T X) T' Y.
Proof.
  propositional.
  induct X.
  invert H.
  interleave_helper.
  specialize (IHX Y (step T [a]) T'); propositional.
  invert H.
  repeat interleave_simp.
  assert (step (interleave (step T [Traversal entrance0 exit0]) T') (lift_traversal_seq inl X) Y)
    by (eapply InterleaveWitness with (X0 := X') (Y1 := Y0); eauto).
  apply IHX in H2.
  invert H2.
  econstructor; eauto.
  exact H3.
  
  induct X.
  interleave_helper.
  specialize (IHX Y (step T [a]) T'); propositional.
  invert H0.
  apply InterleaveWitness with (X1 := a :: X0) (Y1 := Y0); eauto.
  eapply InterleavingStepL; eauto.
Qed.

Lemma interleave_step_r {L L' : Set} : forall X (Y : traversal_seq (L+L')) T T',
  step (interleave T T') (lift_traversal_seq inr X) Y <-> interleave T (step T' X) Y.
Proof.
  propositional.
  induct X.
  invert H.
  interleave_helper.
  specialize (IHX Y T (step T' [a])); propositional.
  invert H.
  repeat interleave_simp.
  assert (step (interleave T (step T' [Traversal entrance0 exit0])) (lift_traversal_seq inr X) Y)
    by (eapply InterleaveWitness with (Y0 := Y') (X1 := X0); eauto).
  apply IHX in H2.
  invert H2.
  econstructor; eauto.
  exact H4.
  
  induct X.
  interleave_helper.
  specialize (IHX Y T (step T' [a])); propositional.
  invert H0.
  apply InterleaveWitness with (Y1 := a :: Y0) (X1 := X0); eauto.
  eapply InterleavingStepR; eauto.
Qed.

Lemma interleave_nonempty_l {L L' : Set} : forall (X : traversal_seq (L+L')) T T',
  interleave T T' X -> exists Y, T Y.
Proof.
  induct X;
  simplify;
  interleave_helper.
Qed.

Lemma interleave_nonempty_r {L L' : Set} : forall (X : traversal_seq (L+L')) T T',
  interleave T T' X -> exists Y, T' Y.
Proof.
  induct X;
  simplify;
  interleave_helper.
Qed.

Lemma interleave_monotonic {L L' : Set} : forall (Y : traversal_seq (L+L')) (T T1 : traversal_seq L -> Prop) (T' T1' : traversal_seq L' -> Prop),
  (forall X : traversal_seq L, T X -> T1 X) ->
  (forall X : traversal_seq L', T' X -> T1' X) ->
  interleave T T' Y -> interleave T1 T1' Y.
Proof.
  induct Y; intros;
  induct H1; eauto.
Qed.

Lemma interleave_equivalent {L L' : Set} : forall T T' S S',
  (forall X, T X <-> T' X) ->
  (forall Y, S Y <-> S' Y) ->
  forall Z : traversal_seq (L+L'), interleave T S Z <-> interleave T' S' Z.
Proof.
  propositional;
  eapply interleave_monotonic; try eassumption; first_order.
Qed.

Definition swap {L L' : Set} (x : L + L') : L' + L :=
  match x with
  | inl a => inr a
  | inr a => inl a
  end.

Lemma interleaving_comm {L L' : Set} : forall Z (X : traversal_seq L) (Y : traversal_seq L'),
  interleaving Y X (lift_traversal_seq swap Z) <-> interleaving X Y Z.
Proof.
  propositional; induct Z; simplify;
  interleave_helper.
Qed.

Definition assoc_l {L M N : Set} (x : L+(M+N)) : (L+M)+N :=
  match x with
  | inl a => inl (inl a)
  | inr (inl a) => inl (inr a)
  | inr (inr a) => inr a
  end.

Definition assoc_r {L M N : Set} (x : (L+M)+N) : L+(M+N) :=
  match x with
  | inr a => inr (inr a)
  | inl (inr a) => inr (inl a)
  | inl (inl a) => inl a
  end.

Lemma interleaving_assoc_r {L1 L2 L3 : Set} : forall (Z : traversal_seq (L1 + (L2 + L3))) X1 X2 X3 Y,
  interleaving X1 X2 Y ->
  interleaving Y X3 (lift_traversal_seq assoc_l Z) ->
  exists Y', interleaving X2 X3 Y' /\ interleaving X1 Y' Z.
Proof.
  induct Z; intros; simplify.
  exists []; propositional; interleave_helper.
  
  repeat interleave_simp;
  match goal with
    | [ X1 : traversal_seq L1, X2 : traversal_seq L2, X3 : traversal_seq L3, Y : traversal_seq (L1+L2) |- _ ] => specialize (IHZ X1 X2 X3 Y)
  end; first_order.
  exists x; propositional; interleave_helper.
  exists (Traversal (inl entrance1) (inl exit1) :: x); propositional; interleave_helper.
  exists (Traversal (inr entrance0) (inr exit0) :: x); propositional; interleave_helper.
Qed.

Lemma interleaving_assoc_l {L1 L2 L3 : Set} : forall (Z : traversal_seq ((L1 + L2) + L3)) X1 X2 X3 Y,
  interleaving X2 X3 Y ->
  interleaving X1 Y (lift_traversal_seq assoc_r Z) ->
  exists Y', interleaving X1 X2 Y' /\ interleaving Y' X3 Z.
Proof.
  induct Z; intros; simplify.
  exists []; propositional; interleave_helper.
  
  repeat interleave_simp;
  match goal with
    | [ X1 : traversal_seq L1, X2 : traversal_seq L2, X3 : traversal_seq L3, Y : traversal_seq (L2+L3) |- _ ] => specialize (IHZ X1 X2 X3 Y)
  end; first_order.
  exists (Traversal (inl entrance0) (inl exit0) :: x); propositional; interleave_helper.
  exists (Traversal (inr entrance1) (inr exit1) :: x); propositional; interleave_helper.
  exists x; propositional; interleave_helper.
Qed.

Lemma interleaving_empty {L L' : Set} : forall (X : traversal_seq L) (Y : traversal_seq L'),
  interleaving X Y [] -> X = [] /\ Y = [].
Proof.
  invert 1; equality.
Qed.

Lemma interleaving_empty_l {L L' : Set} : forall (X : traversal_seq L') Y,
  Y = (lift_traversal_seq inr X : traversal_seq (L+L')) <->
  interleaving [] X Y.
Proof.
  propositional; induct X; interleave_helper;
  invert H; eauto; try discriminate.
  invert H1.
  f_equal; eauto.
Qed.

Lemma interleaving_empty_r {L L' : Set} : forall (X : traversal_seq L) Y,
  Y = (lift_traversal_seq inl X : traversal_seq (L+L')) <->
  interleaving X [] Y.
Proof.
  propositional; induct X; interleave_helper;
  invert H; eauto; try discriminate.
  invert H1.
  f_equal; eauto.
Qed.

Definition sum_fn {A A' B B' : Set} (f : A -> B) (f' : A' -> B') : A+A' -> B+B' := fun x =>
  match x with
  | inl a => inl (f a)
  | inr a' => inr (f' a')
  end.

Lemma interleaving_lift {A A' B B' : Set} : forall (f : A -> B) (f' : A' -> B') Z X Y Z',
  interleaving X Y Z -> 
  Z' = lift_traversal_seq (sum_fn f f') Z ->
  interleaving (lift_traversal_seq f X) (lift_traversal_seq f' Y) Z'.
Proof.
  induct Z; interleave_helper.
Qed.

Lemma interleaving_app {A B : Set} : forall Z Z' (X X' : traversal_seq A) (Y Y' : traversal_seq B),
  interleaving X Y Z ->
  interleaving X' Y' Z' ->
  interleaving (X++X') (Y++Y') (Z++Z').
Proof.
  induct Z; simplify.
  interleave_helper.
  invert H; invert H3.
  eapply InterleavingStepL; eauto.
  eapply InterleavingStepR; eauto.
Qed.


Fixpoint restrict_l {L L' : Set} (X : traversal_seq (L+L')) : traversal_seq L := match X with
  | [] => []
  | Traversal (inl a) (inl b) :: X' => Traversal a b :: restrict_l X'
  | _ :: X' => restrict_l X'
  end.

Fixpoint restrict_r {L L' : Set} (X : traversal_seq (L+L')) : traversal_seq L' := match X with
  | [] => []
  | Traversal (inr a) (inr b) :: X' => Traversal a b :: restrict_r X'
  | _ :: X' => restrict_r X'
  end.

Lemma interleaving_restrict_l {L L' : Set} (Z : traversal_seq (L+L')) X Y :
  interleaving X Y Z ->
  X = restrict_l Z.
Proof.
  induct Z; simplify.
  interleave_helper.
  interleave_helper.
  f_equal.
  eauto.
Qed.

Lemma interleaving_restrict_r {L L' : Set} (Z : traversal_seq (L+L')) X Y :
  interleaving X Y Z ->
  Y = restrict_r Z.
Proof.
  induct Z; simplify.
  interleave_helper.
  interleave_helper.
  f_equal.
  eauto.
Qed.

Lemma interleaving_app' {L L' : Set} (Z Z' : traversal_seq (L+L')) X Y :
  interleaving X Y (Z++Z') ->
  exists A A' B B',
    X = A++A' /\
    Y = B++B' /\
    interleaving A B Z /\
    interleaving A' B' Z'.
Proof.
  induct Z; simplify.
  exists [], X, [], Y; propositional.
  interleave_helper.
  repeat interleave_simp.
  specialize (IHZ Z' X' Y); first_order; subst.
  rewrite app_comm_cons.
  repeat eexists; eauto.
  interleave_helper.
  specialize (IHZ Z' X Y'); first_order; subst.
  rewrite app_comm_cons.
  repeat eexists; eauto.
  interleave_helper.
Qed.

Lemma restrict_l_app {L L' : Set} : forall (X Y : traversal_seq (L+L')),
  restrict_l (X++Y) = restrict_l X ++ restrict_l Y.
Proof.
  induct X; simplify; eauto.
  interleave_helper.
  equality.
Qed.

Lemma restrict_l_concat {L L' : Set} : forall (X : list (traversal_seq (L+L'))),
  concat (map restrict_l X) = restrict_l (concat X).
Proof.
  induct X; simplify; eauto.
  rewrite IHX.
  rewrite restrict_l_app; trivial.
Qed.

Lemma restrict_r_app {L L' : Set} : forall (X Y : traversal_seq (L+L')),
  restrict_r (X++Y) = restrict_r X ++ restrict_r Y.
Proof.
  induct X; simplify; eauto.
  interleave_helper.
  equality.
Qed.

Lemma restrict_r_concat {L L' : Set} : forall (X : list (traversal_seq (L+L'))),
  concat (map restrict_r X) = restrict_r (concat X).
Proof.
  induct X; simplify; eauto.
  rewrite IHX.
  rewrite restrict_r_app; trivial.
Qed.

Lemma In_decomp {L} : forall (a : L) X,
  In a X ->
  exists Y Z, X = Y ++ [a] ++ Z.
Proof.
  induct X; propositional; invert H.
  exists [], X; equality.
  first_order.
  exists (a0 :: x), x0; simplify; equality.
Qed.

Lemma interleave_preserves_l {L L' : Set} : forall (X : traversal_seq L) (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop),
  interleave T T' (lift_traversal_seq inl X) -> T X.
Proof.
    induct X; simplify; interleave_helper.
    eapply IHX; eauto.
Qed.

Lemma interleave_preserves_r {L L' : Set} : forall (X : traversal_seq L') (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop),
  interleave T T' (lift_traversal_seq inr X) -> T' X.
Proof.
  induct X; simplify; interleave_helper.
  eapply IHX; eauto.
Qed.

Lemma interleave_nonempty_l' : forall {L L' : Set} (X : traversal_seq (L+L')) T T',
  prefix_closed T ->
  interleave T T' X ->
  T [].
Proof.
  intros.
  apply interleave_nonempty_l in H0; first_order.
Qed.

Lemma interleave_nonempty_r' : forall {L L' : Set} (X : traversal_seq (L+L')) T T',
  prefix_closed T' ->
  interleave T T' X ->
  T' [].
Proof.
  intros.
  apply interleave_nonempty_r in H0; first_order.
Qed.

Lemma interleave_transitive' : forall {L L' : Set} (X Y : traversal_seq (L+L')) T T' a b c,
  transitive T ->
  transitive T' ->
  replace [Traversal a b; Traversal b c] [Traversal a c] X Y ->
  interleave T T' X ->
  interleave T T' Y.
Proof.
  intros.
  induct X;
  apply replace_decomp in H1; first_order.
  cases x; discriminate.

  cases x.

  
  repeat interleave_simp.
  apply InterleaveWitness with (X := Traversal entrance exit0 :: X'0) (Y0 := Y); interleave_helper.
  eapply H with (X := _); [ .. | eauto ].
  replacement (Traversal entrance exit0).
  apply InterleaveWitness with (X := X0) (Y := Traversal entrance exit0 :: Y'0); interleave_helper.
  eapply H0 with (X := _); [ .. | eauto ].
  replacement (Traversal entrance exit0).

  invert H1.
  invert H2; simplify.
  invert H4; try discriminate; invert H6.
  change (step (interleave T T') (lift_traversal_seq inl [a]) (x ++ Traversal a0 c :: x0)).
  rewrite interleave_step_l.
  eapply IHX; eauto.
  replacement (Traversal a0 c).
  econstructor; eauto; trivial.
  change (step (interleave T T') (lift_traversal_seq inr [a]) (x ++ Traversal a0 c :: x0)).
  rewrite interleave_step_r. 
  eapply IHX; eauto.
  replacement (Traversal a0 c).
  econstructor; eauto; trivial.
Qed.

Lemma interleave_transitive : forall {L L' : Set} (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop),
  transitive T ->
  transitive T' ->
  transitive (interleave T T').
Proof.
  intros.
  unfold transitive.
  intros.
  eapply interleave_transitive'; eauto.
Qed.

Lemma interleave_self_loops' : forall {L L' : Set} (X Y : traversal_seq (L+L')) T T' a,
  self_loops T ->
  self_loops T' ->
  replace [] [Traversal a a] X Y ->
  interleave T T' X ->
  interleave T T' Y.
Proof.
  intros.
  
  induct X;
  apply replace_decomp in H1; first_order.
  cases x; cases x0; try discriminate; subst; simplify.
  cases a.
  apply InterleaveWitness with (X := [Traversal l l]) (Y := []); interleave_helper.
  apply InterleaveWitness with (Y := [Traversal l l]) (X := []); interleave_helper.

  cases x; invert H1.

  invert H2.
  cases a0.
  apply InterleaveWitness with (X1 := Traversal l l :: X0) (Y0 := Y); eauto.
  eapply H; [ .. | eauto ]; replacement (Traversal l l).
  
  repeat (interleave_simp; eauto).
  

  interleave_simp; subst.
  apply InterleaveWitness with (Y0 := Traversal l l :: Y) (X1 := X0); eauto.
  eapply H0; [ .. | eauto ]; replacement (Traversal l l).
  interleave_helper.
  
  
  invert H2.
  invert H4;
  try discriminate; invert H6.
  change (step (interleave T T') (lift_traversal_seq inl [a]) (x ++ Traversal a0 a0 :: x0)).
  rewrite interleave_step_l. 
  eapply IHX; eauto.
  replacement (Traversal a0 a0).
  econstructor; eauto; trivial.
  change (step (interleave T T') (lift_traversal_seq inr [a]) (x ++ Traversal a0 a0 :: x0)).
  rewrite interleave_step_r. 
  eapply IHX; eauto.
  replacement (Traversal a0 a0).
  econstructor; eauto; trivial.
Qed.

Lemma interleave_self_loops : forall {L L' : Set} (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop),
  self_loops T ->
  self_loops T' ->
  self_loops (interleave T T').
Proof.
  intros.
  unfold self_loops.
  intros.
  eapply interleave_self_loops'; eauto.
Qed.

Hint Extern 1 =>
  match goal with
  | [ |- _ [] ] => apply Hne
  end : core.

Definition tensor_product {L L' : Set} (g : state L) (g' : state L') : state (L+L').
Proof.
  apply State with 
      (locs := sum L L')
      (legal := interleave g g').
  - unfold prefix_closed.
    invert 1.
    induct H2.
    cases X; try discriminate; interleave_helper.
    (*eapply InterleaveWitness.*)
    cases X; [cases Y | .. ]; try discriminate; invert H3.
    interleave_helper.
    specialize (IHinterleaving (traverse g [a] (Hpr g [a] X' H0)) g' X Y); propositional.
    interleave_helper.
    cases X; [cases Y | .. ]; try discriminate; invert H3.
    interleave_helper.
    specialize (IHinterleaving g (traverse g' [a] (Hpr g' [a] Y' H1)) X Y); propositional.
    interleave_helper.
  - apply interleave_transitive.
    exact (Htr g).
    exact (Htr g').
  - apply interleave_self_loops.
    exact (Hsl g).
    exact (Hsl g').
  - unfold non_empty. 
    interleave_helper.
Defined.

Record surjection (A B : Set) := Surjection {
  f_surj :> A -> B;
  H_surj : forall (y : B), exists x, f_surj x = y
}.

Notation "A ->> B" := (surjection A B) (at level 99, right associativity).

Record injection (A B : Set) := Injection {
  f_inj :> A -> B;
  H_inj : forall (x y : A), f_inj x = f_inj y -> x = y
}.

Notation "A >-> B" := (injection A B) (at level 99, right associativity).

Definition id_surj (S : Set) : S ->> S.
Proof.
  apply Surjection with (f_surj := fun x => x). 
  eauto.
Defined.

Definition id_inj (S : Set) : S >-> S.
Proof.
  apply Injection with (f_inj := fun x => x). 
  eauto.
Defined.

Definition compose_surj {A B C : Set} (f : B ->> C) (f' : A ->> B) : A ->> C.
Proof.
  apply Surjection with (f_surj := fun x => f (f' x)). 
  intro.
  destruct f, f';
  simplify.
  specialize (H_surj0 y); invert H_surj0.
  specialize (H_surj1 x); invert H_surj1.
  exists x0; trivial.
Defined.

Definition compose_inj {A B C : Set} (f' : B >-> C) (f : A >-> B) : A >-> C.
Proof.
  apply Injection with (f_inj := fun x => f' (f x)). 
  intro.
  destruct f, f';
  simplify.
  apply H_inj0, H_inj1, H.
Defined.

Inductive induced_image {L L' : Set} (f : L -> L') (T : traversal_seq L -> Prop) : traversal_seq L' -> Prop :=
  | InducedImage : forall X, T X -> induced_image f T (lift_traversal_seq f X).

Hint Constructors induced_image : core.

Hint Extern 1 (induced_image ?f _ []) => replace [] with (lift_traversal_seq f []) by equality; constructor : core.

Lemma image_monotonic {L L' : Set} : forall (f : L -> L') X (T T' : traversal_seq L -> Prop),
  (forall Y, T Y -> T' Y) ->
  induced_image f T X -> induced_image f T' X.
Proof.
  invert 1; eauto.
Qed.

Lemma image_step {L L' : Set} : forall (f : L -> L') X Y T,
  induced_image f (step T Y) X ->
  step (induced_image f T) (lift_traversal_seq f Y) X.
Proof.
  unfold step; propositional; simplify.
  invert H.
  unfold lift_traversal_seq.
  rewrite <- map_app.
  constructor.
  assumption.
Qed.

Definition sum_surj {A A' B B' : Set} (f : A ->> B) (f' : A' ->> B') : A+A' ->> B+B'.
Proof.
  apply Surjection with (f_surj := sum_fn f f').
  intro; cases y.
  specialize (H_surj _ _ f b); first_order; subst.
  exists (inl x); trivial.
  specialize (H_surj _ _ f' b); first_order; subst.
  exists (inr x); trivial.
Defined.

Lemma interleave_image {L L' M M': Set} : forall (X : traversal_seq (M + M')) T T' (f : M ->> L) (f' : M' ->> L'),
  interleave T T' X ->
  interleave (induced_image f T) (induced_image f' T') (lift_traversal_seq (sum_surj f f') X).
Proof.
  induct X.
  interleave_helper.
  
  intros.
  
  cases a; cases entrance; cases exit.
  2-3: interleave_helper.
  change (step (interleave (induced_image f T) (induced_image f' T')) (lift_traversal_seq inl [Traversal (f m) (f m0)]) (lift_traversal_seq (sum_surj f f') X)).
  rewrite interleave_step_l.
  eapply interleave_monotonic with (T0 := induced_image f (step T [Traversal m m0]));
  eauto.
  intro; eapply image_step with (Y := [Traversal m m0]).
  apply IHX.
  rewrite <- interleave_step_l.
  assumption.
  change (step (interleave (induced_image f T) (induced_image f' T')) (lift_traversal_seq inr [Traversal (f' m) (f' m0)]) (lift_traversal_seq (sum_surj f f') X)).
  rewrite interleave_step_r.
  eapply interleave_monotonic with (T'0 := induced_image f' (step T' [Traversal m m0]));
  eauto.
  intro; eapply image_step with (Y := [Traversal m m0]).
  apply IHX.
  rewrite <- interleave_step_r.
  assumption.
Qed.


Lemma interleave_trcl_image {L L' M M': Set} : forall (X : traversal_seq (L + L')) T T' (f : M ->> L) (f' : M' ->> L'),
  transitive_closure (induced_image (sum_surj f f') (interleave T T')) X <->
  interleave (transitive_closure (induced_image f T)) (transitive_closure (induced_image f' T')) X.
Proof.
  intros; split.
  - apply tr_closure_minimal.
    apply interleave_transitive; eauto.
    intros.
    eapply interleave_monotonic; try apply TrClosureExtends.
    invert H.
    apply interleave_image; assumption.

  - induct X; intro.
    replace [] with (lift_traversal_seq (sum_surj f f') []) by equality.
    do 2 constructor.
    interleave_helper.
    invert H1; cases X; easy.
    invert H; cases X; easy.
    
    interleave_helper.

    + rewrite cons_app_1 in H0; rewrite cons_app_1.
      remember [Traversal entrance0 exit0] as collapsed.
      replace [Traversal _ _] with (lift_traversal_seq inl [Traversal entrance0 exit0] : traversal_seq (L+L')) by equality.
      rewrite <- Heqcollapsed.
      clear Heqcollapsed.
      apply trcl_split in H0; first_order.
      invert H0.
      apply lift_split in H4; first_order; subst.
      
      specialize (IHX (step T x1) T' f f').

      induct H2.
      apply step_trcl.
      eapply tr_closure_monotonic.
      2: apply IHX.
      intros.
      invert H0.
      replace (lift_traversal_seq inl (lift_traversal_seq f x1))
        with (lift_traversal_seq (sum_surj f f') (lift_traversal_seq inl x1))
        by (do 2 rewrite lift_compose; equality).
      apply image_step.
      invert H2.
      constructor.
      rewrite interleave_step_l.
      unfold step.
      interleave_helper.
      econstructor; try eassumption.
      eapply tr_closure_monotonic; [ .. | eauto].
      propositional; subst; eauto.
      eapply TrClosureContract; eauto.
      constructor.
      apply lift_replace with (f0 := inl : L -> (L+L')) in H0.
      simplify.
      eauto.
      
    + rewrite cons_app_1 in H1; rewrite cons_app_1.
      remember [Traversal entrance0 exit0] as collapsed.
      replace [Traversal _ _] with (lift_traversal_seq inr [Traversal entrance0 exit0] : traversal_seq (L+L')) by equality.
      rewrite <- Heqcollapsed.
      clear Heqcollapsed.
      apply trcl_split in H1; first_order.
      invert H1.
      apply lift_split in H4; first_order; subst.
      
      specialize (IHX T (step T' x1) f f').

      induct H2.
      apply step_trcl.
      eapply tr_closure_monotonic.
      2: apply IHX.
      intros.
      invert H1.
      replace (lift_traversal_seq inr (lift_traversal_seq f' x1))
        with (lift_traversal_seq (sum_surj f f') (lift_traversal_seq inr x1))
        by (do 2 rewrite lift_compose; equality).
      apply image_step.
      invert H2.
      constructor.
      rewrite interleave_step_r.
      unfold step.
      interleave_helper.
      econstructor; try eassumption.
      eapply tr_closure_monotonic; [ .. | eauto].
      propositional; subst; eauto.
      eapply TrClosureContract; eauto.
      constructor.
      apply lift_replace with (f0 := inr : L' -> (L+L')) in H1.
      simplify.
      eauto.
Qed.

Definition quotient {L L' : Set} (g : state L') (f : surjection L' L) : state L.
Proof.
  intros.
  apply State with (locs := L) (legal := transitive_closure (induced_image f g)).
  - apply tr_closure_preserves_pr.
    unfold prefix_closed; intros.
    invert H.
    apply lift_split in H0; invert H0; invert H; propositional; subst.
    constructor.
    pose proof (Hpr g).
    eauto.
  - eauto.
  - apply tr_closure_preserves_sl.
    unfold self_loops; intros.
    apply replace_decomp in H;
    pose proof (H_surj _ _ f a); first_order; subst.

    invert H0.
    apply lift_split in H; first_order; subst.
    replace (_ ++ _) with (lift_traversal_seq f (x2 ++ [Traversal x x] ++ x3)) by (unfold lift_traversal_seq; rewrite map_app; equality).
    constructor.
    eapply (Hsl g); eauto.
  - unfold non_empty.
    replace [] with (lift_traversal_seq f []) by equality.
    eauto.
Defined.

Inductive induced_preimage {L L' : Set} (f : L' -> L) (T : traversal_seq L -> Prop) : traversal_seq L' -> Prop :=
  | InducedPreimage : forall X, T (lift_traversal_seq f X) -> induced_preimage f T X.

Hint Constructors induced_preimage : core.

Lemma preimage_monotonic {L L' : Set} : forall (f : L' -> L) X (T T' : traversal_seq L -> Prop),
  (forall Y, T Y -> T' Y) ->
  induced_preimage f T X -> induced_preimage f T' X.
Proof.
  invert 1; eauto.
Qed.

Lemma preimage_step {L L' : Set} : forall (f : L' -> L) X Y Y' T,
  induced_preimage f (step T Y) X ->
  lift_traversal_seq f Y' = Y ->
  step (induced_preimage f T) Y' X.
Proof.
  unfold step; propositional; simplify.
  subst.
  invert H.
  constructor.
  unfold lift_traversal_seq.
  rewrite map_app.
  assumption.
Qed.

Definition sum_inj {A A' B B' : Set} (f : A >-> B) (f' : A' >-> B') : A+A' >-> B+B'.
Proof.
  apply Injection with (f_inj := sum_fn f f').
  intros; cases x; cases y; try discriminate.
  invert H.
  apply (H_inj _ _ f) in H1; equality.
  invert H.
  apply (H_inj _ _ f') in H1; equality.
Defined.

Lemma interleave_preimage {L L' M M': Set} : forall (X : traversal_seq (M + M')) T T' (f : M >-> L) (f' : M' >-> L'),
  induced_preimage (sum_inj f f') (interleave T T') X <->
  interleave (induced_preimage f T) (induced_preimage f' T') X.
Proof.
  propositional.
  - induct X; invert H.
    interleave_helper.
    repeat interleave_simp; invert H3; invert H5.
    change (step (interleave (induced_preimage f T) (induced_preimage f' T')) (lift_traversal_seq inl [Traversal m0 m]) X).
    apply interleave_step_l.
    eapply interleave_monotonic.
    intros; eapply preimage_step; eauto.
    eauto.
    apply IHX.
    constructor.
    apply InterleaveWitness with (X0 := X') (Y0 := Y); eauto.
    change (step (interleave (induced_preimage f T) (induced_preimage f' T')) (lift_traversal_seq inr [Traversal m0 m]) X).
    apply interleave_step_r.
    eapply interleave_monotonic.
    eauto.
    intros; eapply preimage_step; eauto.
    apply IHX.
    constructor.
    apply InterleaveWitness with (X1 := X0) (Y := Y'); eauto.
  - invert H; constructor; invert H0; invert H1.
    interleave_helper.
    induct X;
    interleave_helper.
    eapply IHX with (T := (step T [Traversal (f entrance0) (f exit0)])); eauto.
    eapply IHX with (T' := (step T' [Traversal (f' entrance0) (f' exit0)])); eauto.
Qed.

Definition substate {L L' : Set} (g : state L') (f : injection L L') : state L.
  (* I'm assuming f is injective, which might not be the best definition *)
Proof.
  intros.
  apply State with (locs := L) (legal := induced_preimage f g);
    [ .. | constructor; simplify; apply (Hne g)];
    [ unfold prefix_closed | unfold transitive | unfold self_loops ];
    intros;
    constructor;
    repeat match goal with
      | [ H: induced_preimage _ _ _ |- _ ] => invert H
      | [ H: replace _ _ _ _ |- _ ] => apply replace_decomp in H; first_order; subst
    end;
    unfold lift_traversal_seq in *;
    rewrite map_app in *;
    simplify.
  eauto using (Hpr g).
  eapply (Htr g); eauto;
  replacement (Traversal (f a) (f c)).
  eapply (Hsl g); eauto;
  replacement (Traversal (f a) (f a)).
Defined.

Notation "g (+) g'" := (tensor_product g g') (at level 50, left associativity).
Notation "g /~ f" := (quotient g f) (at level 45, left associativity).
Notation "g |_ f" := (substate g f) (at level 45, left associativity).
Notation "f [+] f'" := (sum_surj f f') (at level 50, left associativity).
Notation "f <+> f'" := (sum_inj f f') (at level 50, left associativity).
Notation "f >>->> f'" := (compose_surj f f') (at level 60, right associativity).
Notation "f >->-> f'" := (compose_inj f f') (at level 60, right associativity).

Lemma tensor_product_comm {L L'} : forall (g : state L) (g' : state L'),
  g (+) g' == g' (+) g.
Proof.
  simplify.
  apply Isomorphism with (f_iso := swap) (f'_iso := swap); intro.
  cases l; equality.
  cases r; equality.
  propositional;
  invert H;
  apply interleaving_comm in H2;
  try rewrite lift_compose_id in H2 by equality;
  eapply InterleaveWitness; eauto.
Defined.

Lemma tensor_product_assoc {L M N} : forall (g : state L) (h : state M) (i : state N),
  g (+) (h (+) i) == (g (+) h) (+) i.
Proof.
  simplify.
  apply Isomorphism with (f_iso := assoc_l) (f'_iso := assoc_r);
  simplify;
  try equality.
  propositional.
  repeat interleave_simp.
  eapply interleaving_assoc_r in H2; eauto; first_order.
  eapply InterleaveWitness; eauto.
  
  repeat interleave_simp.
  eapply interleaving_assoc_l with (Z := (lift_traversal_seq assoc_l X)) in H4; first_order; eauto.
  rewrite lift_compose_id; equality.
Defined.

Definition sum_0_l {L : Set} : Fin.t 0 + L -> L.
Proof.
  intro.
  cases H.
  invert t.
  exact l.
Defined.

Definition sum_0_r {L : Set} : L + Fin.t 0 -> L.
Proof.
  intro.
  cases H.
  exact l.
  invert t.
Defined.

Definition sum_0_r_surj {L : Set} : L + Fin.t 0 ->> L.
Proof.
  apply Surjection with (f_surj := sum_0_r).
  intro.
  exists (inl y).
  equality.
Defined.

Definition sum_0_r_inj {L : Set} : L + Fin.t 0 >-> L.
Proof.
  apply Injection with (f_inj := sum_0_r).
  intros.
  cases x; cases y; simplify; eauto;
  try match goal with
  | [ t : Fin.t 0 |- _ ] => invert t
  end;
  equality.
Defined.

Definition empty_state := indiscrete_on (Fin.t 0).

Lemma tensor_product_id_r {L} : forall (g : state L),
  g (+) empty_state == g.
Proof.
  intro.
  apply Isomorphism with (f_iso := sum_0_r) (f'_iso := inl);
  simplify; [ cases l; [ equality | invert t ] | equality | .. ].
  propositional.
  replace X with (lift_traversal_seq inl (lift_traversal_seq sum_0_r X) : traversal_seq (L + Fin.t 0))
    by (apply lift_compose_id; intros; cases x; try equality; invert t).
  econstructor; eauto.
  apply interleaving_empty_r; eauto.
  
  eapply interleave_preserves_l.
  replace (lift_traversal_seq inl (lift_traversal_seq sum_0_r X) : traversal_seq (L + Fin.t 0)) with X
    by (apply eq_sym; apply lift_compose_id; intros; cases x; try equality; invert t).
  eauto.
Defined.

Lemma tensor_product_id_l {L} : forall (g : state L),
  empty_state (+) g == g.
Proof.
  intro.
  eapply isomorphic_trans.
  apply tensor_product_comm.
  apply tensor_product_id_r.
Defined.

Lemma quotient_quotient : forall {L M N : Set} (g : state L) (f : L ->> M) (f' : M ->> N),
  g /~ f /~ f' === g /~ (f' >>->> f).
Proof.
  unfold identical; propositional; simplify.
  eapply tr_closure_monotonic; [ intros | eassumption ].
  invert H0.
  rewrite <- lift_compose.
  eauto.
  
  eapply tr_closure_minimal; eauto.
  eapply tr_closure_monotonic; [ intros | eassumption ].
  invert H0.
  induct H1.
  invert H0.
  apply TrClosureExtends.
  rewrite lift_compose.
  eauto.
  
  eapply TrClosureContract with (a0 := f' a) (b0 := f' b) (c0 := f' c); eauto.
  replace [_; _] with (lift_traversal_seq f' [Traversal a b; Traversal b c]) by equality.
  replace [_] with (lift_traversal_seq f' [Traversal a c]) by equality.
  eapply lift_replace; assumption.
Defined.

Lemma quotient_identity {L} : forall (g : state L),
  g /~ (id_surj L) === g.
Proof.
  unfold identical; intros.
  propositional; simplify.
  rewrite <- lift_id.
  eauto.
  
  eapply tr_closure_minimal; [apply Htr | .. | eauto].
  intros.
  invert H0.
  rewrite lift_id; assumption.
Defined.

Lemma substate_substate : forall {L M N : Set} (g : state N) (f : M >-> N) (f' : L >-> M),
  g |_ f |_ f' === g |_ (f >->-> f').
Proof.
  unfold identical; intros.
  propositional;
  simplify;
  invert H; try invert H0;
  repeat constructor;
  rewrite lift_compose in *; assumption.
Defined.

Lemma substate_identity {L} : forall (g : state L),
  g |_ (id_inj L) === g.
Proof.
  unfold identical; intros.
  propositional;
  [ constructor | invert H ];
  simplify;
  trivial.
Defined.

Lemma tensor_product_quotient {L L' M M' : Set} : forall (g : state L) (g' : state L') (f : L ->> M) (f' : L' ->> M'),
  g /~ f (+) g' /~ f' === (g (+) g') /~ (f [+] f').
Proof.
  unfold identical; intros.
  simplify.
  apply interleave_trcl_image.
Defined.

Lemma tensor_product_substate  {L L' M M' : Set} : forall (g : state M) (g' : state M') (f : L >-> M) (f' : L' >-> M'),
  g |_ f (+) g' |_ f' === (g (+) g') |_ (f <+> f').
Proof.
  unfold identical; intros.
  simplify.
  apply interleave_preimage.
Defined.

(*Record complement {A S : Set} (i : S >-> A) : Set := Complement {
  x_comp : A;
  H_comp : forall (x : S), ~ i x = x_comp
}.

Definition extend_from_subset {A S B extend_: Set} (i : S >-> A) (f : S -> B) : A -> B + complement i.
Admitted.*)

(*Lemma quotient_substate : forall {L L' : Set} (g : state) (f : L >-> g) (f' : _ ->> L'),
  exists (S : Set) (F : g ->> S) (F' : L' >-> S),
  g |_ f /~ f' == g /~ F |_ F'.
Proof.*)
(*  intros.
  do 3 eexists.
  exists (fun x : L' => x), (fun x : L' => x); constructor; eauto.
  propositional; simplify.
  invert H.
  induct H0.
  invert H.*)
(*Admitted.*)

Lemma tensor_product_isomorphic {L L' M M'} : forall (g : state L) (g' : state L') (h : state M) (h' : state M'),
  g == g' ->
  h == h' ->
  g (+) h == g' (+) h'.
Proof.
  intros.
  invert H; invert H0.
  apply Isomorphism with (f_iso := sum_fn f_iso f_iso0) (f'_iso := sum_fn f'_iso f'_iso0); simplify.
  cases l; simplify; equality.
  cases r; simplify; equality.
  propositional.
  invert H.
  apply InterleaveWitness with (X1 := lift_traversal_seq f'_iso X0) (Y0 := lift_traversal_seq f'_iso0 Y).
  apply H_iso_iff; rewrite lift_compose_id; eauto.
  apply H_iso_iff0; rewrite lift_compose_id; eauto.
  eapply interleaving_lift; eauto.
  rewrite lift_compose_id; trivial.
  intro; cases x; simplify; equality.
  
  invert H.
  apply InterleaveWitness with (X1 := lift_traversal_seq f_iso X0) (Y0 := lift_traversal_seq f_iso0 Y).
  apply H_iso_iff; assumption.
  apply H_iso_iff0; assumption.
  eapply interleaving_lift; eauto.
Defined.

Lemma tensor_product_identical {L M} : forall (g g' : state L) (h h' : state M),
  g === g' ->
  h === h' ->
  g (+) h === g' (+) h'.
Proof.
  unfold identical; propositional; simplify;
  invert H1;
  apply H in H2;
  apply H0 in H3;
  eauto.
Qed. 

Lemma quotient_isomorphic {L L' M : Set} : forall (g : state L) (g' : state L') (q : L ->> M) (q' : L' ->> M),
  (* g == g', and ... *)
  forall (iso : g == g'),
  (* ... the isomorphism sends q to q' *)
  (forall (l : L), q l = q' (f_iso iso l)) ->
  (forall (l' : L'), q' l' = q (f'_iso iso l')) ->
  g /~ q === g' /~ q'.
Proof.
  unfold identical; intros.
  propositional;
  simplify.
  eapply tr_closure_monotonic; [ .. | eassumption ].
  intros.
  invert H2.
  erewrite lift_eq by apply H0.
  rewrite <- lift_compose.
  constructor.
  apply (H_iso_iff iso).
  rewrite lift_compose_id; eauto using (H_iso_r iso).

  eapply tr_closure_monotonic; [ .. | eassumption ].
  intros.
  invert H2.
  erewrite lift_eq by apply H.
  rewrite <- lift_compose.
  constructor.
  apply (H_iso_iff iso).
  assumption.
Qed.

Lemma substate_isomorphic {L M M' : Set} : forall (g : state M) (g' : state M') (i : L >-> M) (i' : L >-> M'),
  (* g == g', and ... *)
  forall (iso : g == g'),
  (* ... the isomorphism sends i to i' *)
  (forall (l : L), i l = (f'_iso iso) (i' l)) ->
  (forall (l : L), i' l = (f_iso iso) (i l)) ->
  g |_ i === g' |_ i'.
Proof.
  unfold identical; intros.
  propositional; simplify;
  invert H1;
  constructor.
  apply (H_iso_iff iso).
  rewrite lift_compose.
  erewrite lift_eq by (symmetry; apply H0).
  eauto.
  erewrite lift_eq by apply H0.
  rewrite <- lift_compose.
  apply (H_iso_iff iso); assumption.
Qed.

Definition isomorphic_surj {L M} (g : state L) (h : state M) : g == h -> (L ->> M).
Proof.
  intro.
  apply Surjection with (f_surj := f_iso H).
  intro.
  exists (f'_iso H y).
  eauto using H_iso_r.
Defined.

Definition isomorphic_inj {L M} (g : state L) (h : state M) : g == h -> (L >-> M).
Proof.
  intro.
  apply Injection with (f_inj := f_iso H).
  intros.
  rewrite <- (H_iso_l H x), <- (H_iso_l H y).
  equality.
Defined.

Fixpoint tensor_product_multi (gs : list locState) : locState := match gs with
  | [] => LocState empty_state
  | g :: gs' => LocState (g (+) tensor_product_multi gs')
end.

Notation "((+)) g" := (tensor_product_multi g) (at level 30, no associativity).

Lemma tensor_product_app : forall gs gs',
  ((+)) (gs ++ gs') == ((+)) gs (+) ((+)) gs'.
Proof.
  induct gs; simplify.
  apply isomorphic_symm.
  apply tensor_product_id_l.
  eapply isomorphic_trans.
  eapply tensor_product_isomorphic.
  apply isomorphic_refl.
  apply IHgs.
  apply tensor_product_assoc.
Defined.

Lemma Forall_app : forall (A : Type) (P : A -> Prop) (xs ys : list A),
  (Forall P xs /\ Forall P ys) <->
  Forall P (xs ++ ys).
Proof.
  induct xs; propositional; eauto; simplify.
  invert H0; constructor; eauto.
  rewrite <- IHxs; eauto.
  invert H.
  rewrite <- IHxs in H3.
  constructor; propositional.
  invert H.
  rewrite <- IHxs in H3; propositional.
Qed.

Hint Resolve Forall_app : core.

Inductive simulates (class : locState -> Prop) : locState -> Prop :=
  | SimulatesTrivial : simulates class (LocState empty_state)
  | SimulatesSelf : forall g : locState, class g -> simulates class g
  | SimulatesTensorProduct : forall g g',
      simulates class g ->
      simulates class g' ->
      simulates class (LocState (g (+) g'))
  | SimulatesQuotient : forall {L : Set} (g : locState) (f : locs g ->> L),
      simulates class g ->
      simulates class (LocState (g /~ f))
  | SimulatesSubstate : forall {L : Set} (g : locState) (f : L >-> locs g),
      simulates class g ->
      simulates class (LocState (g |_ f))
  | SimulatesIdentical : forall {L : Set} (g g' : state L),
      simulates class (LocState g) ->
      g === g' ->
      simulates class (LocState g').

Hint Constructors simulates : core.

Notation "c ~~> g" := (simulates c g) (at level 70, no associativity).

Record simple_simulation class {L : Set} (g : state L) := SimpleSimulation {
  sim_locs : Set;
  sim_gs : list locState;
  sim_q : locs (((+)) sim_gs) ->> sim_locs;
  sim_i : L >-> sim_locs;
  sim_H_class : Forall class sim_gs;
  sim_H_works : ((+)) sim_gs /~ sim_q |_ sim_i === g;
}.

Definition simulates_multi : forall class gs,
  Forall class gs -> class ~~> ((+)) gs.
Proof.
  induct gs; propositional.
  apply SimulatesTrivial.
  apply SimulatesTensorProduct.
  apply SimulatesSelf.
  invert H; assumption.
  simplify.
  apply IHgs.
  invert H; assumption.
Defined.

Definition simple_sufficient {L : Set} : forall class (g : state L),
  simple_simulation class g -> class ~~> (LocState g).
Proof.
  intros.
  invert X.
  eapply SimulatesIdentical.
  2: eassumption.
  apply (SimulatesSubstate class (LocState (((+)) sim_gs0 /~ sim_q0))).
  apply SimulatesQuotient.
  apply simulates_multi.
  assumption.
Qed.

Lemma simulates_order {L : Set} : forall (class : locState -> Prop) (g : state L),
  class ~~> LocState g ->  exists (_ : simple_simulation class g), True.
Proof.
  intros.
  induct H;
  repeat match goal with
  | [ A : class ~~> ?g, B : context[?g=_] |- _ ] => specialize (B (locs g) g)
  end;
  repeat match goal with
  | [ x : locState |- _ ] => destruct x as [? x]
  end;
  simplify; propositional;
  repeat match goal with
  | [ A : exists _, True |- _ ] => invert A
  end;
  repeat match goal with
  | [ x : simple_simulation _ _ |- _ ] => destruct x
  end;
  eexists; trivial.
  admit.
  - apply SimpleSimulation with
      (sim_gs := [LocState g])
      (sim_q := sum_0_r_surj)
      (sim_i := id_inj _);
    eauto.
    simplify.
    apply identical_trans with (h := (g (+) empty_state) /~ sum_0_r_surj).
    apply substate_identity.
    apply identical_trans with (h := g /~ id_surj _).
    apply quotient_isomorphic with (iso := tensor_product_id_r _); eauto.
    apply quotient_identity.
  - pose proof (tensor_product_app sim_gs0 sim_gs1).
    apply SimpleSimulation with 
      (sim_gs := sim_gs0 ++ sim_gs1)
      (sim_q := sim_q0 [+] sim_q1 >>->> isomorphic_surj _ _ H1)
      (sim_i := sim_i0 <+> sim_i1).
    apply Forall_app; eauto.
    apply identical_trans with (h := ((+)) (sim_gs0 ++ sim_gs1) 
      /~ isomorphic_surj (((+)) (sim_gs0 ++ sim_gs1)) (((+)) sim_gs0 (+) ((+)) sim_gs1) H1
      /~ (sim_q0 [+] sim_q1)
      |_ (sim_i0 <+> sim_i1)).
    apply identical_symm.
    apply substate_isomorphic with (iso := identical_isomorphic(quotient_quotient _ _ _)); eauto.
    apply identical_trans with (h := (((+)) sim_gs0 (+) ((+)) sim_gs1) 
      /~ (sim_q0 [+] sim_q1)
      |_ (sim_i0 <+> sim_i1)).
    eapply substate_isomorphic.
    Unshelve.
    4: eapply identical_isomorphic, quotient_isomorphic.
    1-2: equality.
    Unshelve.
    4: apply isomorphic_trans with (h := (((+)) sim_gs0 (+) ((+)) sim_gs1) /~ id_surj _).
    5: apply identical_isomorphic, quotient_identity.
    4: apply identical_isomorphic, quotient_isomorphic with (iso := H1); eauto using (H_iso_r H1).
    2-3: equality.
    
    apply identical_trans with (h := ((((+)) sim_gs0 /~ sim_q0) (+) (((+)) sim_gs1 /~ sim_q1))
      |_ (sim_i0 <+> sim_i1)).
      
    apply identical_symm.
    apply substate_isomorphic with (iso := identical_isomorphic (tensor_product_quotient _ _ _ _)); eauto.
    eapply identical_trans.
    apply identical_symm.
    apply tensor_product_substate.
    eauto.
    apply tensor_product_identical; eauto.
  - (*apply SimpleSimulation with
      (sim_gs := sim_gs0)
      (sim_q := )*)
    (* requires quotient_substate *)
    admit.
  - apply SimpleSimulation with
      (sim_gs := sim_gs0)
      (sim_q := sim_q0)
      (sim_i := sim_i0 >->-> f);
    eauto.
    eapply identical_trans.
    apply identical_symm.
    apply substate_substate.
    apply substate_isomorphic with (iso := identical_isomorphic sim_H_works0); eauto.
  - apply SimpleSimulation with
      (sim_gs := sim_gs0)
      (sim_q := sim_q0)
      (sim_i := sim_i0);
    eauto using identical_trans.
Admitted.

Lemma simulates_isomorphic : forall c (g g' : locState),
  g == g' ->
  c ~~> g ->
  c ~~> g'.
Proof.
  intros.
  destruct g, g'.
  eapply SimulatesIdentical.
  eapply SimulatesQuotient with (f := isomorphic_surj _ _ H).
  assumption.
  simplify.
  eapply identical_trans.
  2: apply quotient_identity.
  apply quotient_isomorphic with (iso := H);
  eauto using (H_iso_r H).
Qed.

Hint Resolve simulates_isomorphic : core.

Definition inj_0 (S : Set) : Fin.t 0 >-> S.
Proof.
  apply Injection with (f_inj := fun x : Fin.t 0 => match x with end).
  intro.
  invert x.
Defined.

Definition all_simulate_empty : forall (class : locState -> Prop) g,
  class g ->
  class ~~> LocState (indiscrete_on (Fin.t 0)).
Proof.
  intros.
  eapply SimulatesIdentical.
  apply SimulatesSubstate with (f := inj_0 _).
  apply SimulatesSelf; eassumption.
  unfold identical; propositional; simplify; trivial.
  constructor.
  cases X; simplify; eauto.
  cases t.
  invert entrance.
Defined.

Lemma simulates_trans : forall (c c' : locState -> Prop) g,
  (forall h, c' h -> c ~~> h) ->
  c' ~~> g ->
  c ~~> g.
Proof.
  intros.
  induct H0; eauto.
Qed.