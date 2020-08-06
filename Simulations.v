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
    simplify; try discriminate; eauto).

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

(*Lemma interleaving_empty {L L' : Set} : forall (X : traversal_seq L) (Y : traversal_seq L'),
  interleaving X Y [] -> X = [] /\ Y = [].
Proof.
  invert 1; propositional; discriminate.
Qed.*)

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

(*Lemma interleave_comm {L L' : Set} : forall (X : traversal_seq (L + L')) (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop),
  interleave T' T (lift_traversal_seq swap X) <-> interleave T T' X.
Proof.
  propositional; induct X; simplify.
  interleave_helper.
  interleave_helper.

  2: interleave_helper.
Qed.*)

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

Lemma interleaving_assoc {L1 L2 L3 : Set} : forall (Z : traversal_seq (L1 + (L2 + L3))) X1 X2 X3 Y,
  interleaving X1 X2 Y ->
  interleaving Y X3 (lift_traversal_seq assoc_l Z) ->
  exists Y', interleaving X2 X3 Y' /\ interleaving X1 Y' Z.
Proof.
  induct Z; intros; simplify.
  exists []; propositional; interleave_helper.
  
  interleave_helper;
  match goal with
    | [ X1 : traversal_seq L1, X2 : traversal_seq L2, X3 : traversal_seq L3, Y : traversal_seq (L1+L2) |- _ ] => specialize (IHZ X1 X2 X3 Y)
  end; first_order.
  exists x; propositional; interleave_helper.
  exists (Traversal (inl entrance1) (inl exit1) :: x); propositional; interleave_helper.
  exists (Traversal (inr entrance0) (inr exit0) :: x); propositional; interleave_helper.
Qed.

(*Lemma interleave_assoc {L1 L2 L3 : Set} : forall (X : traversal_seq (L1 + (L2 + L3))) (T1 : traversal_seq L1 -> Prop) (T2 : traversal_seq L2 -> Prop) (T3 : traversal_seq L3 -> Prop),
  interleave (interleave T1 T2) T3 (lift_traversal_seq assoc_l X) <->
  interleave T1 (interleave T2 T3) X.
Proof.
  propositional; induct X;
  invert H; simplify;
  interleave_helper.

apply IHX.
  eapply interleave_equivalent; [ .. | eassumption ].
  rewrite inl_t';
  intro; rewrite interleave_step_l; tauto.
  tauto.

  1-2: apply interleave_nonempty_l in H1; first_order;
  unfold  step in H; simplify;
  interleave_helper. 

  eapply interleave_equivalent with
    (T' := T1)
    (S' := interleave (step T2 [Traversal l2 l1]) T3).
  tauto.
  rewrite inl_t';
  intro; rewrite interleave_step_l; tauto.
  apply IHX.
  eapply interleave_equivalent; [ .. | eassumption ].
  rewrite inr_t';
  intro; rewrite interleave_step_r; tauto.
  tauto.  

  apply interleave_equivalent with
    (T' := T1)
    (S' := interleave T2 (step T3 [Traversal l0 l])).
  tauto.
  rewrite inr_t';
  intro; rewrite interleave_step_r; tauto.
  eauto.

  apply interleave_equivalent with
    (T' := interleave (step T1 [Traversal entrance exit]) T2)
    (S' := T3);
    [ rewrite inl_t'; intro; apply interleave_step_l; trivial
    | tauto
    | eauto].
  
  apply interleave_equivalent with
    (T' := interleave T1 (step T2 [Traversal l0 l]))
    (S' := T3);
    [ rewrite inr_t'; intro; apply interleave_step_r; trivial
    | tauto | .. ].
  apply IHX.
  eapply interleave_equivalent; [ .. | eassumption ].
  tauto.
  rewrite inl_t';
  intro; rewrite interleave_step_l; tauto.
  
  1-2: apply interleave_nonempty_r in H1; first_order;
  unfold step in H; simplify;
  interleave_helper.
  
  apply IHX.
  eapply interleave_equivalent; [ .. | eassumption ].
  tauto.
  rewrite inr_t';
  intro; rewrite interleave_step_r; tauto.
Qed.*)

Lemma interleaving_empty_l {L L' : Set} : forall (X : traversal_seq L'),
  interleaving [] X (lift_traversal_seq inr X : traversal_seq (L+L')).
Proof.
  induct X; interleave_helper.
Qed.

Lemma interleaving_empty_r {L L' : Set} : forall (X : traversal_seq L),
  interleaving X [] (lift_traversal_seq inl X : traversal_seq (L+L')).
Proof.
  induct X; interleave_helper.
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

Definition tensor_product (g g' : state) : state.
Proof.
  apply State with 
      (locs := sum g g')
      (legal := interleave g g').
  - unfold prefix_closed.
    invert 1.
    induct H2.
    cases X; try discriminate; interleave_helper.
    (*eapply InterleaveWitness.*)
    cases X; [cases Y | .. ]; try discriminate; invert x.
    interleave_helper.
    specialize (IHinterleaving g' Y0 H1 (traverse g [a] (Hpr g [a] X' H0)) X Y X'); propositional.
    interleave_helper.
    cases X; [cases Y | .. ]; try discriminate; invert x.
    interleave_helper.
    specialize (IHinterleaving (traverse g' [a] (Hpr g' [a] Y' H1)) Y' H1 g X Y X0); propositional.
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
  induct Y;
  invert H; simplify;
  eauto.

  unfold lift_traversal_seq.
  rewrite <- map_app.
  change (induced_image f T (lift_traversal_seq f (a :: Y ++ X0))).
  eauto.
Qed.

Definition sum_surj {A A' B B' : Set} (f : A ->> B) (f' : A' ->> B') : A+A' ->> B+B'.
Proof.
  apply Surjection with (f_surj := fun x => match x with
    | inl a => inl (f a)
    | inr a => inr (f' a)
    end).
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

Definition quotient {L : Set} (g : state) (f : surjection g L) : state.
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

Definition substate {L : Set} (g : state) (f : injection L g) : state.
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

Inductive simulates (class : state -> Prop) : state -> Prop :=
  | SimulatesSelf : forall g, class g -> simulates class g
  | SimulatesTensorProduct : forall g g',
      simulates class g ->
      simulates class g' ->
      simulates class (tensor_product g g')
  | SimulatesQuotient : forall {L : Set} (g : state) (f : surjection g L),
      simulates class g ->
      simulates class (quotient g f)
  | SimulatesSubstate : forall {L : Set} (g : state) (f : injection L g),
      simulates class g ->
      simulates class (substate g f)
  | Simulatesisomorphic : forall g g',
      simulates class g ->
      g == g' ->
      simulates class g'.

Hint Constructors simulates : core.

Lemma tensor_product_comm : forall g g',
  tensor_product g g' == tensor_product g' g.
Proof.
  simplify.
  exists swap, swap.
  apply Isomorphism; simplify;
  try equality.
  propositional;
  invert H;
  apply interleaving_comm in H2;
  try rewrite lift_compose_id in H2 by equality;
  eapply InterleaveWitness; eauto.
Qed.

Lemma tensor_product_assoc : forall g h i,
  tensor_product g (tensor_product h i) == tensor_product (tensor_product g h) i.
Proof.
  simplify.
  exists assoc_l, assoc_r.
  apply Isomorphism; simplify;
  try equality.
  propositional.
  repeat interleave_simp;
  eapply interleaving_assoc in H2; eauto; first_order;
  eapply InterleaveWitness; eauto.
  
  repeat interleave_simp.
  eapply interleaving_assoc in H2; eauto; first_order.
  eapply InterleaveWitness; eauto.
  (* need interleaving_assoc_r and _l *)

  try rewrite lift_compose_id in H2 by equality;
  apply interleave_assoc.
Qed.

Definition sum_0_r {L : Set} : L + Fin.t 0 -> L.
Proof.
  intro.
  cases H.
  exact l.
  invert t.
Defined.

Lemma tensor_product_id_r : forall g,
  tensor_product g (indiscrete (Fin.t 0)) == g.
Proof.
  simplify.
  exists sum_0_r, inl.
  apply Isomorphism; simplify; [ cases l; [ equality | invert t ] | equality | .. ].
  propositional.
  replace X with (lift_traversal_seq inl (lift_traversal_seq sum_0_r X) : traversal_seq (g + Fin.t 0))
    by (apply lift_compose_id; intros; cases x; try equality; invert t).
  apply interleave_extends_l; eauto.
  
  eapply interleave_preserves_l.
  replace (lift_traversal_seq inl (lift_traversal_seq sum_0_r X) : traversal_seq (g + Fin.t 0)) with X
    by (apply eq_sym; apply lift_compose_id; intros; cases x; try equality; invert t).
  eauto.
Qed.

Lemma tensor_product_id_l : forall g,
  tensor_product (indiscrete (Fin.t 0)) g == g.
Proof.
  intro.
  eapply isomorphic_trans.
  apply tensor_product_comm.
  apply tensor_product_id_r.
Qed.

Lemma quotient_quotient : forall {L L' : Set} (g : state) (f : g ->> L) (f' : L ->> L'),
  quotient (quotient g f) f' == quotient g (compose_surj f' f).
Proof.
  intros.
  exists (fun x : L' => x), (fun x : L' => x); constructor; eauto.
  propositional;
  simplify.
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
Qed.

Lemma quotient_identity : forall g,
  quotient g (id_surj g) == g.
Proof.
  intro.
  destruct g.
  exists (fun x : locs => x), (fun x : locs => x); constructor;
  simplify; eauto.
  propositional; eauto.
  rewrite <- lift_id; eauto.
  induct H.
  invert H.
  simplify; trivial.
  eapply tr_closure_minimal; eauto.
Qed.

Lemma substate_substate : forall {L L' : Set} (g : state) (f : L >-> g) (f' : L' >-> L),
  substate (substate g f) f' == substate g (compose_inj f f').
Proof.
  intros.
  exists (fun x : L' => x), (fun x : L' => x); constructor; eauto.
  propositional;
  simplify;
  invert H; try invert H0;
  repeat constructor;
  rewrite lift_compose in *; assumption.
Qed.

Lemma substate_identity : forall g,
  substate g (id_inj g) == g.
Proof.
  intro.
  destruct g.
  exists (fun x : locs => x), (fun x : locs => x); constructor; eauto; simplify.
  propositional;
  [ constructor | invert H ];
  simplify;
  trivial.
Qed.

Lemma tensor_product_quotient : forall {L L' : Set} (g g' : state) (f : g ->> L) (f' : g' ->> L'),
  exists (F : tensor_product g g' ->> L + L'),
  tensor_product (quotient g f) (quotient g' f') == quotient (tensor_product g g') F.
Proof.
  intros.
  exists (sum_surj f f'). 
  exists id, id.
  apply Isomorphism; eauto.
  simplify.
  apply interleave_trcl_image.
Qed.



Lemma tensor_product_substate : forall {L L' : Set} (g g' : state) (f : L >-> g) (f' : L' >-> g'),
  exists (F : L + L' >-> tensor_product g g'),
  tensor_product (substate g f) (substate g' f') == substate (tensor_product g g') F.
Proof.
  simplify.
  exists (sum_inj f f').
Admitted.

Record complement {A S : Set} (i : S >-> A) : Set := Complement {
  x_comp : A;
  H_comp : forall (x : S), ~ i x = x_comp
}.

Definition extend_from_subset {A S B extend_: Set} (i : S >-> A) (f : S -> B) : A -> B + complement i.
Admitted.

Lemma quotient_substate : forall {L L' : Set} (g : state) (f : L >-> g) (f' : _ ->> L'),
  exists (S : Set) (F : g ->> S) (F' : L' >-> S),
  quotient (substate g f) f' == substate (quotient g F) F'.
Proof.
  intros.
  do 3 eexists.
  exists (fun x : L' => x), (fun x : L' => x); constructor; eauto.
  propositional; simplify.
  invert H.
  induct H0.
  invert H.
Admitted.

Lemma tensor_product_isomorphic : forall g g' h h',
  g == g' ->
  h == h' ->
  tensor_product g h == tensor_product g' h'.
Admitted.

Lemma quotient_isomorphic : forall {L : Set} (g g' : state) (q : g ->> L) (q' : g' ->> L) (f : g -> g') (f' : g' -> g),
  (* g == g', and ... *)
  isomorphic_by g g' f f' ->
  (* ... the isomorphism sends q to q' *)
  (forall (l : g), q l = q' (f l)) ->
  (forall (l' : g'), q' l' = q (f' l')) ->
  quotient g q == quotient g' q'.
Proof.
  intros.
  exists (fun x : L => x), (fun x : L => x); constructor; eauto.
  propositional;
  simplify.
  eapply tr_closure_monotonic; [ .. | eassumption ].
  intros.
  invert H3.
  invert H.
  erewrite lift_eq by apply H1.
  rewrite <- lift_compose.
  constructor.
  apply H6.
  rewrite lift_compose.
  erewrite <- lift_eq by (symmetry; apply H5).
  rewrite lift_id.
  assumption.

  eapply tr_closure_monotonic; [ .. | eassumption ].
  intros.
  invert H3.
  invert H.
  erewrite lift_eq by apply H0.
  rewrite <- lift_compose.
  constructor.
  apply H6.
  assumption.
Qed.

Lemma substate_isomorphic : forall {L : Set} (g g' : state) (i : L >-> g) (i' : L >-> g') (f : g -> g') (f' : g' -> g),
  (* g == g', and ... *)
  isomorphic_by g g' f f' ->
  (* ... the isomorphism sends i to i' *)
  (forall (l : L), i l = f' (i' l)) ->
  (forall (l : L), i' l = f (i l)) ->
  substate g i == substate g' i'.
Proof.
  intros.
  exists (fun x : L => x), (fun x : L => x); constructor; eauto.
  invert H.
  propositional; simplify;
  invert H;
  constructor.
  apply H4.
  rewrite lift_compose.
  erewrite lift_eq by (symmetry; apply H1).
  eauto.
  erewrite lift_eq by apply H1.
  rewrite <- lift_compose.
  apply H4; assumption.
Qed.

Fixpoint tensor_product_multi (gs : list state) : state := match gs with
  | [] => indiscrete (Fin.t 0)
  | g :: gs' => tensor_product g (tensor_product_multi gs')
end.

Lemma tensor_product_app : forall gs gs', 
  tensor_product_multi (gs ++ gs') == tensor_product (tensor_product_multi gs) (tensor_product_multi gs').
Proof.
  induct gs; simplify.
  apply isomorphic_symm.
  apply tensor_product_id_l.
  eapply isomorphic_trans.
  apply tensor_product_isomorphic.
  apply isomorphic_refl.
  apply IHgs.
  apply tensor_product_assoc.
Qed.

Notation "c ~~> g" := (simulates c g) (at level 70, no associativity).

Lemma simulates_order : forall (class : state -> Prop) (g : state),
  class ~~> g ->
  exists (L : Set) (gs : list state) (q : _ ->> L) (i : g >-> L),
    Forall class gs /\
    (substate (quotient (tensor_product_multi gs) q) i) == g.
Proof.
  induct 1.
  exists g, [g].
  simplify.
  eexists.
  exists (id_inj g).
  split.
  repeat constructor; assumption.
  eapply isomorphic_trans.
  eapply substate_isomorphic.
  (* a mess, unless I can define substate_isomorphic better *)
Admitted.

Definition inj_0 (S : Set) : Fin.t 0 >-> S.
Proof.
  apply Injection with (f_inj := fun x : Fin.t 0 => match x with end).
  intro.
  invert x.
Defined.

Lemma all_simulate_empty : forall class,
  (exists g, class g) ->
  class ~~> indiscrete (Fin.t 0).
Proof.
  invert 1.
  eapply Simulatesisomorphic.
  apply SimulatesSubstate with (f := inj_0 x).
  apply SimulatesSelf; eassumption.
  exists (fun x => x), (fun x => x); constructor; simplify;
  [invert l | invert l' | ..].
  propositional.
  cases X.
  constructor.
  simplify.
  apply (Hne x).
  destruct t; invert entrance.
Qed.

Lemma simulates_trans : forall (c c' : state -> Prop) g,
  (forall h, c' h -> c ~~> h) ->
  c' ~~> g ->
  c ~~> g.
Proof.
  induct 2; eauto.
Qed.