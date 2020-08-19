Require Import Frap.Frap Gadgets Simulations.

Definition simulation_closed (class : locState -> Prop) :=
  forall (g : locState), class ~~> g -> class g.

Lemma simulation_induction (class : locState -> Prop) :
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

Definition rev_seq {L} (X : traversal_seq L) : traversal_seq L := map
  (fun x => match x with Traversal a b => Traversal b a end)
  (rev X).

Definition reversible (g : locState) := forall (X Y : traversal_seq (locs g)),
  g X -> g Y ->
  g (X ++ rev_seq X ++ Y).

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
  apply simulation_induction;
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
      unfold lift_traversal_seq; rewrite <- map_app.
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

Lemma discrete_closed : simulation_closed discrete.
Proof.
  apply simulation_induction; unfold discrete; unfold identical;
  simplify; propositional.
  - cases X; [ eauto | destruct t; invert entrance ].
  - apply pr_closure_minimal with (T' := fun X => exists Y, X = map (fun x => Traversal x x) Y) in H1; eauto.
    first_order; subst.
    induct x.
    interleave_helper; eauto.
    simplify.
    cases a.
    change (step (interleave g g') (lift_traversal_seq inl [Traversal l l]) (map (fun z => Traversal z z) x)).
    apply interleave_step_l.
    eapply interleave_monotonic; [ .. | eauto ]; eauto.
    intros.
    interleave_helper.
    unfold step; simplify.
    eapply Hsl.
    2: exact H1.
    replacement (Traversal l l).
    (* there must be a better way *)
    rewrite (cons_app_1 _ X).
    eauto.

    unfold prefix_closed; simplify.
    first_order.
    apply eq_sym in H2.
    apply map_split in H2.
    first_order.
    exists x0; equality.
    clear; intros.
    apply sl_closure_minimal with (T' := fun X => exists Y, X = map (fun x => Traversal x x) Y) in H; eauto.
    unfold self_loops; simplify; subst.
    first_order.
    subst.
  

  interleave_helper.

  all: try match goal with
  | [ X : traversal_seq (Fin.t 0) |- _ ] => cases X; [ eauto | destruct t; invert entrance ]
  end.
  admit.