Require Import Frap.Frap Gadgets Simulations.

Definition simulation_closed (class : locState -> Prop) :=
  forall (g : locState), class ~~> g -> class g.

Lemma closure_induction (class : locState -> Prop) :
  class (LocState empty_state) ->
  (forall g g', class g -> class g' -> class (LocState (g (+) g'))) ->
  (forall {L} g (f : locs g ->> L), class g -> class (LocState (g /~ f))) ->
  (forall {L} g (f : L >-> locs g), class g -> class (LocState (g |_ f))) ->
  (forall {L} (g g' : state L), class (LocState g) -> g === g' -> class (LocState g')) ->
  simulation_closed class.
Proof.
  unfold simulation_closed.
  intros.
  induct H4; eauto.
Qed.

Lemma closed_isomorphic : forall class (g g' : locState),
  simulation_closed class ->
  g == g' ->
  class g ->
  class g'.
Proof.
  eauto.
Qed.

Lemma closed_extensionality : forall c c',
  (forall g, c' g <-> c g) ->
  simulation_closed c ->
  simulation_closed c'.
Proof.
  unfold simulation_closed; intros.
  apply H.
  apply H0.
  eapply simulates_trans. 
  2: eassumption.
  propositional.
  apply SimulatesSelf.
  apply H in H2.
  assumption.
Qed.

Lemma closure_closed : forall c,
  simulation_closed (simulates c).
Proof.
  unfold simulation_closed; intros.
  eapply simulates_trans; eauto.
Qed.

(* gadget classes *)



Definition one_state (g : locState) := forall (t : traversal (locs g)) (H : g [t]),
  g === traverse g [t] H.

Definition discrete (g : locState) := g === discrete_on (locs g).
Definition indiscrete (g : locState) := g === indiscrete_on (locs g).

Notation "X ^" := (map
  (fun x => match x with Traversal a b => Traversal b a end)
  (rev X)) (at level 30).

Lemma rev_app {L : Set} : forall (X Y : traversal_seq L),
  (X++Y)^ = Y^++X^.
Proof.
  induct X; simplify; trivial.
  repeat rewrite map_app.
  rewrite IHX.
  simplify.
  equality.
Qed.

Lemma rev_involution {L : Set} : forall (X : traversal_seq L),
  X^^ = X.
Proof.
  induct X; simplify; trivial.
  rewrite map_app; simplify.
  rewrite rev_app.
  destruct a.
  rewrite IHX.
  equality.
Qed.

Lemma interleaving_rev {L L' : Set} : forall Z (X : traversal_seq L) (Y : traversal_seq L'),
  interleaving X Y Z -> interleaving (X^) (Y^) (Z^).
Proof.
  induct Z; propositional; simplify.
  apply interleaving_empty in H; propositional; subst.
  constructor; eauto.
  interleave_helper;
  repeat rewrite map_app; simplify.
  rewrite <- (app_nil_r (Y^)).
  apply interleaving_app; eauto.
  eapply InterleavingStepL; eauto; constructor; eauto.
  rewrite <- (app_nil_r (X^)).
  apply interleaving_app; eauto.
  eapply InterleavingStepR; eauto; constructor; eauto.
Qed.

Hint Resolve interleaving_rev : core.

Lemma trcl_rev {L : Set} : forall T T' (X : traversal_seq L),
  transitive_closure T X ->
  (forall X, T X <-> T' (X^)) ->
  transitive_closure T' (X^).
Proof.
  induct 1; intros.
  apply TrClosureExtends.
  apply H0; assumption.
  apply TrClosureContract with
    (Y0 := Y^)
    (a0 := c)
    (b0 := b)
    (c0 := a).
  apply replace_decomp in H; first_order; subst.
  simplify.
  repeat rewrite rev_app.
  simplify.
  repeat rewrite map_app.
  eauto.
  eauto.
Qed.

Lemma lift_rev {L L' : Set} : forall (f : L -> L') X,
  (lift_traversal_seq f X)^ = lift_traversal_seq f (X^).
Proof.
  induct X; simplify; eauto.
  repeat rewrite map_app; destruct a; simplify.
  rewrite IHX.
  rewrite lift_app.
  equality.
Qed.

Definition reversible (g : locState) := forall (X Y : traversal_seq (locs g)),
  g X -> g Y ->
  g (X ++ X^ ++ Y).

Inductive maybe_reversed (I : Set) :=
  | forwards : I -> maybe_reversed I
  | backwards : I -> maybe_reversed I.

Definition mr_realize {I L : Set} (f : I -> traversal_seq L) (mr : maybe_reversed I) : traversal_seq L :=
    match mr with
    | forwards _ X => f X
    | backwards _ X => f X ^
    end.

(*
  represents an 'algebraic' class 
  elements of alg_index_set are variables for traversal sequences
  given instantiations for these variables,
    alg_antecedents is some concatenations of them, and
    alg_consequent represents a concatenation of them and their reverses
*)
Record algebraic_class_rep := AlgClass {
  alg_index_set : Set;
  alg_antecedents : list alg_index_set -> Prop;
  alg_consequent : list (maybe_reversed alg_index_set)
}.

(*
  the class represented: gadgets with the property that
  for any instantiation of the variables,
  if all of the antecedents are legal,
  then the consequent is legal
*)
Definition class_from_alg_rep (rep : algebraic_class_rep) (g : locState) : Prop := match rep with
  | AlgClass i antes conseq => forall (f : i -> traversal_seq (locs g)),
      (forall (ante : list i), antes ante -> g (concat (map f ante))) ->
      g (concat (map (mr_realize f) conseq))
  end.
(* this class should be closed if every variable is in at most (exactly?) one antecedent *)

Inductive one :=
  | one_A.

Inductive two :=
  | two_A
  | two_B.


Definition reversible_alg := AlgClass two
  (fun x => x = [two_A] \/ x = [two_B])
  [forwards _ two_A; backwards _ two_A; forwards _ two_B].

Lemma reversible_equivalent : forall g, reversible g <-> class_from_alg_rep reversible_alg g.
Proof.
  unfold reversible; propositional; simplify.
  pose proof (H0 [two_A]); simplify; propositional.
  pose proof (H0 [two_B]); simplify; propositional.
  eauto.
  specialize (H (fun x => match x with
    | two_A => X
    | two_B => Y
    end)).
  simplify.
  apply H.
  propositional; subst; simplify; assumption.
Qed.

Definition reusable_alg := AlgClass one
  (fun x => x = [one_A])
  [forwards _ one_A; forwards _ one_A].

Lemma one_state_characterization : forall g,
  one_state g <-> exists (f : traversal (locs g) -> Prop),
  forall X, g X <-> Forall f X.
Proof.
  propositional.
  exists (fun t => g [t]).
  propositional.
  induct X; constructor.
  eapply Hpr; exact H0.
  apply IHX.
  rewrite cons_app_1 in H0.
  specialize (H a (Hpr _ _ _ H0) X).
  apply H; simplify.
  exact H0.
  induct X; eauto.
  invert H0.
  specialize (H a H3 X).
  simplify.
  apply H.
  eauto.

  invert H.
  do 3 intro; propositional.
  simplify.
  apply H0 in H1.
  apply H0.
  invert H1.
  assumption.
  
  apply  H0.
  constructor.
  apply H0 in H.
  invert H; assumption.
  apply H0 in H1; assumption.
Qed.

Lemma one_state_closed : simulation_closed one_state.
Proof.
  eapply closed_extensionality.
  apply one_state_characterization.
  apply closure_induction;
  simplify; propositional;
  first_order.
  - exists (fun x => True).
    propositional.
    induct X; eauto.
  - exists (fun t => match t with
      | Traversal (inl a) (inl b) => x0 (Traversal a b)
      | Traversal (inr a) (inr b) => x (Traversal a b)
      | _ => False
      end
      ).
    propositional.
    interleave_helper.
    induct X; eauto;
    constructor.
    repeat interleave_simp.
    apply H in H2; invert H2; assumption.
    apply H0 in H3; invert H3; assumption.
    repeat interleave_simp.
    apply H in H2.
    invert H2.
    apply H in H7.
    eauto.
    apply H0 in H3.
    invert H3.
    apply H0 in H7.
    eauto.
    
    induct X.
    interleave_helper.
    invert H1; propositional.
    repeat interleave_simp; try contradiction.
    
    exists (Traversal l0 l :: X0) Y; eauto.
    apply H; apply H in H2.
    constructor; eauto.
    eapply InterleavingStepL; eauto.
    exists X0 (Traversal l0 l :: Y); eauto.
    apply H0; apply H0 in H3.
    constructor; eauto.
    eapply InterleavingStepR; eauto.
  - (* 'there's a sequence of traversals that maps to this, after tr closure *)
    exists (fun t => exists X : traversal_seq (locs g), Forall x X /\ transitive_closure (fun Y => Y = lift_traversal_seq f X) [t]).
    propositional.
    + induct X; eauto; constructor.
      rewrite cons_app_1 in H0.
      apply (Hpr (g /~ f)) in H0.
      simplify.
      apply trcl_witness in H0.
      first_order.
      invert H0.
      exists X0; propositional.
      apply H; assumption.
      apply IHX.
      rewrite cons_app_1 in H0.
      apply trcl_split in H0.
      first_order.
      invert H0.
      apply lift_split in H3; first_order; subst.
      apply H in H4.
      apply Forall_app in H4; propositional.
      eapply tr_closure_monotonic; [ .. | eauto ].
      propositional; subst.
      constructor.
      apply H; assumption.
    + induct X; eauto.
      invert H0; first_order.
      apply trcl_witness in H2; first_order.
      rewrite cons_app_1.
      apply trcl_split.
      exists (lift_traversal_seq f x0), x1.
      propositional.
      invert H2.
      rewrite <- lift_app.
      constructor.
      apply H in H5; apply H.
      apply Forall_app; eauto.
  - exists (fun t => match t with
      | Traversal a b => x (Traversal (f a) (f b))
      end).
    propositional.
    invert H0.
    induct X; eauto; simplify; constructor;
    apply H in H1; invert H1.
    destruct a; assumption.
    apply IHX, H; assumption.
    
    constructor.
    apply H.
    induct X; simplify; eauto; constructor; invert H0.
    destruct a; assumption.
    eauto.
Qed.

Lemma discrete_characterization : forall g,
  discrete g <-> forall X, g X <-> Forall (fun t => match t with Traversal a b => a=b end) X.
Proof.
  unfold discrete, identical.
  simplify.
  enough (forall X : traversal_seq (locs g),
      prefix_closed_closure (self_loop_closure (transitive_closure
              (fun x : traversal_seq (locs g) => False \/ x = []))) X <->
      Forall
        (fun t : traversal (locs g) => match t with
         | Traversal a b => a = b end) X) by first_order.
  propositional.
  - eapply pr_closure_minimal in H.
    eassumption.
    unfold prefix_closed; simplify.
    apply Forall_app in H0; propositional.
    intros.
    eapply sl_closure_minimal in H0.
    eassumption.
    unfold self_loops; simplify.
    apply replace_decomp in H1; first_order; subst.
    apply Forall_app; apply Forall_app in H2; propositional.
    apply Forall_app; apply Forall_app in H3; propositional.
    eauto.
    intros.
    eapply tr_closure_minimal in H1.
    eassumption.
    unfold transitive; simplify.
    apply replace_decomp in H2; first_order; subst.
    apply Forall_app; apply Forall_app in H3; propositional.
    apply Forall_app; apply Forall_app in H4; propositional.
    invert H3; invert H8.
    eauto.
    propositional; subst; constructor.
  - apply PrClosureExtends.
    eapply sl_closure_monotonic.
    apply TrClosureExtends.
    induct X; eauto.
    invert H; destruct a; subst.
    propositional.
    eapply SLClosureAddLoop; eauto.
    replacement (Traversal exit exit).
Qed.

Lemma discrete_closed : simulation_closed discrete.
Proof.
  eapply closed_extensionality.
  apply discrete_characterization.
  apply closure_induction;
  simplify; propositional.
  - cases X; [ eauto | destruct t; invert entrance ].
  - induct X; eauto; destruct a; constructor.
    interleave_helper.
    apply H in H2; invert H2; reflexivity.
    apply H0 in H3; invert H3; reflexivity.
    apply IHX.
    repeat interleave_simp.
    apply H in H2; invert H2; apply H in H7.
    exists X' Y; eauto.
    apply H0 in H3; invert H3; apply H0 in H7.
    exists X0 Y'; eauto.
  - induct X.
    exists [] []; eauto; constructor; eauto.
    invert H1; propositional.
    repeat interleave_simp.
    exists (Traversal l l :: X0) Y; eauto.
    apply H in H2.
    apply H; constructor; eauto.
    interleave_helper.
    exists X0 (Traversal l l :: Y); eauto.
    apply H0 in H3.
    apply H0; constructor; eauto.
    interleave_helper.
  - eapply tr_closure_minimal in H0; eauto.
    unfold transitive; simplify.
    apply replace_decomp in H1; first_order; subst.
    apply Forall_app; apply Forall_app in H2; propositional.
    apply Forall_app; apply Forall_app in H3; propositional.
    invert H2; invert H7; constructor; trivial.
    propositional.    
    invert H1.
    apply H in H2.
    induct X0; constructor; invert H2; destruct a; equality.
  - apply TrClosureExtends.
    induct X; eauto.
    invert H0; destruct a; subst.
    pose proof (H_surj _ _ f exit); first_order; subst.
    invert H1.
    change (induced_image f g (lift_traversal_seq f (Traversal x x :: X0))).
    constructor.
    eapply Hsl; eauto.
    replacement (Traversal x x).
  - invert H0.
    induct X; constructor; simplify; destruct a;
    apply H in H1; invert H1.
    eauto using H_inj.
    apply H in H4; propositional.
  - constructor.
    apply H.
    induct X; constructor; destruct a; invert H0; equality.
  - first_order.
  - first_order.
Qed.

Lemma indiscrete_not_closed : ~ simulation_closed indiscrete.
Proof.
  unfold simulation_closed; intro.
  assert (indiscrete ~~> (LocState (discrete_on (Fin.t 2)))).
  apply simulates_isomorphic with (g := LocState (indiscrete_on (Fin.t 1) (+) indiscrete_on (Fin.t 1))).
  eapply Isomorphism with (f_iso := fun x => match x with
    | inl _ => Fin.F1
    | inr _ => Fin.FS Fin.F1
    end).
  Unshelve.
  6: intro; invert H0; [ exact (inl Fin.F1) | exact (inr Fin.F1) ].
  all: simplify.
  cases l;
  unfold eq_rec_r;
  simplify;
  f_equal.
Admitted.

Lemma reversible_closed : simulation_closed reversible.
Proof.
  apply closure_induction; unfold reversible; simplify; propositional.
  - invert H1; invert H2.
    exists (X0 ++ X0^ ++ X1)
           (Y0 ++ Y0^ ++ Y1);
    eauto.
    repeat apply interleaving_app; eauto.
  - apply trcl_witness in H0; apply trcl_witness in H1;
    first_order.
    apply trcl_split.
    exists x0, (x0^ ++ x).
    propositional.
    invert H1; invert H0.
    rewrite lift_rev.
    repeat rewrite <- lift_app.
    constructor.
    eauto.
    apply trcl_split.
    exists (x0^), x;
    propositional.
    eapply trcl_rev; eauto.
    propositional.
    equality.
    rewrite <- (rev_involution X0), <- (rev_involution x0).
    equality.
  - invert H0; invert H1.
    constructor.
    repeat rewrite lift_app.
    rewrite <- lift_rev.
    eauto.
  - apply H0.
    apply H; apply H0; assumption.
Qed.

Lemma alg_class_closed : forall (alg_class : algebraic_class_rep),
  forall (s : alg_index_set alg_class -> list (alg_index_set alg_class)), 
    (forall (i : alg_index_set alg_class), alg_antecedents alg_class (s i) /\
         (forall (A : list (alg_index_set alg_class)),
              alg_antecedents alg_class A ->
              A = s i <->
              In i A)) ->
  simulation_closed (class_from_alg_rep alg_class).
Proof.
  intros.
  destruct alg_class; unfold class_from_alg_rep; simplify.
  apply closure_induction; simplify; propositional.
  - specialize (H0 (fun x => restrict_l (f x))).
    specialize (H1 (fun x => restrict_r (f x))).

    exists 
      (concat (map (mr_realize (fun x : alg_index_set0 => restrict_l (f x))) alg_consequent0))
      (concat (map (mr_realize (fun x : alg_index_set0 => restrict_r (f x))) alg_consequent0)).
    apply H0.
    intros;
    specialize (H2 ante); propositional;
    rewrite <- map_map;
    rewrite restrict_l_concat;
    invert H4;
    apply interleaving_restrict_l in H6; equality.
    apply H1.
    intros;
    specialize (H2 ante); propositional;
    rewrite <- map_map;
    rewrite restrict_r_concat;
    invert H4;
    apply interleaving_restrict_r in H6; equality.
    
    assert (forall (i : alg_index_set0), interleaving (restrict_l (f i)) (restrict_r (f i)) (f i)).
      intro.
      specialize (H i); propositional.
      specialize (H2 (s i)); propositional.
      specialize (H4 (s i)); propositional.
      apply In_decomp in H2; first_order.
      rewrite H2 in H.
      repeat rewrite map_app in H.
      repeat rewrite concat_app in H.
      invert H; first_order.
      apply interleaving_app' in H7; first_order.
      apply interleaving_app' in H9; first_order.
      simplify.
      specialize (interleaving_restrict_l _ _ _ H11);
      specialize (interleaving_restrict_r _ _ _ H11);
      equality.

    clear H; clear H0; clear H1; clear H2.
    induct alg_consequent0; simplify.
    interleave_helper.
    apply interleaving_app.
    cases a; simplify; eauto.
    apply IHalg_consequent0; eauto.
  - (* seems to require choice: I need to pick a specific preimage (under f0 and trcl) of each variable's instatiation *)
    admit.
  - specialize (H0 (fun x => lift_traversal_seq f (f0 x))).
    assert (forall ante : list alg_index_set0,
        alg_antecedents0 ante ->
        g (concat (map (fun x : alg_index_set0 => lift_traversal_seq f (f0 x)) ante))).
      intros.
      specialize (H1 ante); propositional.
      invert H3.
      rewrite <- map_map.
      unfold lift_traversal_seq.
      rewrite <- concat_map; eauto.
    propositional.
    constructor.
    unfold lift_traversal_seq.
    rewrite concat_map.
    rewrite map_map.
    erewrite map_ext; eauto.
    intro.
    cases a; simplify;
    eauto using lift_rev.
  - apply H1.
    apply H0.
    intros.
    apply H1.
    eauto.
Admitted.

Corollary reversible_closed' : simulation_closed reversible.
Proof.
  eapply closed_extensionality.
  apply reversible_equivalent.
  apply alg_class_closed with (s := fun x => [x]).
  unfold reversible_alg; simplify; propositional.
  cases i; equality.
  1,3: rewrite H; constructor; trivial.
  all: subst; invert H; trivial; invert H0.
Qed.

Corollary reusable_closed : simulation_closed (class_from_alg_rep reusable_alg).
Proof.
  apply alg_class_closed with (s := fun x => [x]).
  unfold reusable_alg; simplify; propositional.
  cases i; equality.
  rewrite H0; constructor; trivial.
  subst; invert H0; trivial; invert H.
Qed.