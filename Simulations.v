Require Import Frap.Frap Gadgets.

Definition inl_t {L L' : Set} (X : traversal L) : traversal (L + L') :=
  match X with
  | Traversal a b => Traversal (inl a) (inl b)
  end.

Definition inr_t {L L' : Set} (X : traversal L') : traversal (L + L') :=
  match X with
  | Traversal a b => Traversal (inr a) (inr b)
  end.

(* interleave traversal sequences from two sets, for tensor products *)
Inductive interleave {L L' : Set} : (traversal_seq L -> Prop) -> (traversal_seq L' -> Prop) -> traversal_seq (L+L') -> Prop :=
  | InterleaveEmpty : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop), T [] -> T' [] -> interleave T T' []
  | InterleaveStepL : forall X a T T', interleave (step T [a]) T' X -> interleave T T' ([inl_t a] ++ X)
  | InterleaveStepR : forall X a T T', interleave T (step T' [a]) X -> interleave T T' ([inr_t a] ++ X)
.

Hint Constructors interleave : core.

Lemma interleave_monotonic {L L' : Set} : forall (Y : traversal_seq (L+L')) (T T1 : traversal_seq L -> Prop) (T' T1' : traversal_seq L' -> Prop),
  (forall X : traversal_seq L, T X -> T1 X) ->
  (forall X : traversal_seq L', T' X -> T1' X) ->
  interleave T T' Y -> interleave T1 T1' Y.
Proof.
  induct Y; intros.
  induct H1; eauto.
  
  invert H1; eauto. 
  apply InterleaveStepL;
  apply IHY with (T := step T [a0]) (T' := T'); eauto.
  apply InterleaveStepR;
  apply IHY with (T' := step T' [a0]) (T := T); eauto.
Qed.

Lemma interleave_comm {L L' : Set} : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) (X : traversal_seq (L + L')),
  interleave T T' X <-> interleave T' T (lift_traversal_seq (fun x => match x with
    | inl x' => inr x'
    | inr x' => inl x'
    end
    ) X).
Proof.
Admitted.

Lemma interleave_extends_l {L L' : Set} : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) (X : traversal_seq L),
  T' [] -> T X -> interleave T T' (lift_traversal_seq inl X).
Proof.
Admitted.

Lemma interleave_assoc {L1 L2 L3 : Set} : forall (T1 : traversal_seq L1 -> Prop) (T2 : traversal_seq L2 -> Prop) (T3 : traversal_seq L3 -> Prop) (X : traversal_seq (L1 + (L2 + L3))),
  interleave T1 (interleave T2 T3) X <-> interleave (interleave T1 T2) T3 (lift_traversal_seq
           (fun x : L1 + (L2 + L3) =>
            match x with
            | inl x' => inl (inl x')
            | inr (inl x') => inl (inr x')
            | inr (inr x') => inr x'
            end) X).
Proof.
Admitted.

Lemma interleave_extends_r {L L' : Set} : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) (X : traversal_seq L'),
  T [] -> T' X -> interleave T T' (lift_traversal_seq inr X).
Proof.
Admitted.

Lemma interleave_preserves_l {L L' : Set} : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) (X : traversal_seq L),
  interleave T T' (lift_traversal_seq inl X) -> T X.
Proof.
Admitted.

Lemma interleave_preserves_r {L L' : Set} : forall (T : traversal_seq L -> Prop) (T' : traversal_seq L' -> Prop) (X : traversal_seq L'),
  interleave T T' (lift_traversal_seq inr X) -> T' X.
Proof.
Admitted.

Lemma interleave_nonempty_l : forall {L L' : Set} (X : traversal_seq (L+L')) T T',
  prefix_closed T ->
  interleave T T' X ->
  T [].
Proof.
  induct X; simplify.
  invert H0; trivial.
  invert H0.
  apply H with (Y := [a0]); simplify.
  eapply IHX with (T := step T [a0]).
  apply step_pr; assumption.
  eassumption.
  eapply IHX with (T' := step T' [a0]); assumption.
Qed.

Lemma interleave_nonempty_r : forall {L L' : Set} (X : traversal_seq (L+L')) T T',
  prefix_closed T' ->
  interleave T T' X ->
  T' [].
Proof.
  induct X; simplify.
  invert H0; trivial.
  invert H0.
  eapply IHX with (T := step T [a0]); assumption.
  apply H with (Y := [a0]); simplify.
  eapply IHX with (T' := step T' [a0]).
  apply step_pr; assumption.
  eassumption.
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
    induct 1.
    cases X; eauto; discriminate.
    cases X; [cases Y | .. ]; try discriminate; invert x.
    eauto.
    constructor.
    apply interleave_nonempty_l in H.
    eapply IHinterleave with (g0 := traverse g [a] H); eauto.
    apply step_pr, (Hpr g).
    
    cases X; [cases Y | .. ]; try discriminate; invert x.
    eauto.
    constructor.
    apply interleave_nonempty_r in H.
    eapply IHinterleave with (g'0 := traverse g' [a] H); eauto.
    apply step_pr, (Hpr g').
  - unfold transitive.
    induct X.
    induct Y; simplify;
    repeat match goal with
      | [ H : interleave _ _ (_ :: _) |- _ ] => invert H
      | [ H : interleave _ _ [] |- _ ] => invert H
      | [ H : context[inl_t ?x] |- _ ] => destruct x; invert H
      | [ H : context[inr_t ?x] |- _ ] => destruct x; invert H
      (*| [ H : traversal _ |- _ ] => destruct H*)
      | [ |- context[Traversal (inl ?a) (inl ?b)] ] => replace (Traversal (inl a) (inl b)) with (inl_t (Traversal a b) : traversal (g+g')) by equality
      | [ |- context[Traversal (inr ?a) (inr ?b)] ] => replace (Traversal (inr a) (inr b)) with (inr_t (Traversal a b) : traversal (g+g')) by equality
    end.
    unfold step in *.
    pose proof (Htr g).
    unfold transitive in *.
    eapply H with (X := []) (Y := []) in H1. (* was that really necessary? *)
    repeat constructor; assumption.
    
    unfold step in *.
    pose proof (Htr g').
    unfold transitive in *.
    eapply H with (X := []) (Y := []) in H2.
    repeat constructor; assumption.
    (* these are getting messy enough that there's probably a better way to define interleave *)
Admitted.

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
    invert H.
    apply lift_split in H0; invert H0; invert H; propositional; subst.
    pose proof (H_surj _ _ f a); invert H.
    replace (Traversal (f x1) (f x1) :: lift_traversal_seq f x0)
      with (lift_traversal_seq f (Traversal x1 x1 :: x0)) by equality.
    unfold lift_traversal_seq.
    rewrite <- map_app.
    constructor.
    pose proof (Hsl g).
    eauto.
  - unfold non_empty.
    constructor.
    replace [] with (lift_traversal_seq f []) by equality.
    constructor.
    apply (Hne g).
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
    invert H;
    unfold lift_traversal_seq in *;
    rewrite map_app in *;
    simplify;
    [ pose proof (Hpr g) | pose proof (Htr g) | pose proof (Hsl g) ];
    eauto.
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
Admitted.

Lemma tensor_product_assoc : forall g h i,
  tensor_product g (tensor_product h i) == tensor_product (tensor_product g h) i.
Admitted.

Lemma tensor_product_id_r : forall g,
  tensor_product g (indiscrete (Fin.t 0)) == g.
Admitted.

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
  unfold lift_traversal_seq.
  rewrite map_app.
  simplify.
  apply TrClosureContract with (b0 := f' b).
  replace (Traversal (f' a) (f' b) :: (Traversal (f' b) (f' c)) :: map _ Y)
    with (lift_traversal_seq f' (Traversal a b :: Traversal b c :: Y)) by equality.
  unfold lift_traversal_seq.
  rewrite <- map_app.
  assumption.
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
Admitted.

Lemma tensor_product_substate : forall {L L' : Set} (g g' : state) (f : L >-> g) (f' : L' >-> g'),
  exists (F : L + L' >-> tensor_product g g'),
  tensor_product (substate g f) (substate g' f') == substate (tensor_product g g') F.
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