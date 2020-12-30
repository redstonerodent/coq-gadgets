Require Import Frap.Frap Gizmos Simulations.

Lemma Fin_cases : forall n (f : Fin.t n),
    match n return Fin.t n -> Prop with
    | O => fun _ => False
    | _ => fun f => f = Fin.F1 \/ exists f', f = Fin.FS f'
    end f.
Proof.
  destruct f; eauto.
Qed.

Lemma singleton : forall x : Fin.t 1, x = Fin.F1.
Proof.
  intro.
  destruct (Fin_cases _ x).
  - assumption.
  - destruct H.
    destruct (Fin_cases _ x0).
Qed.

Fixpoint InOnce {A : Type} (a : A) (l : list A) : Prop := match l with
  | [] => False
  | b :: m => (b = a -> ~ In a m) /\ (b <> a -> InOnce a m)
  end.

Definition simulation_closed (class : locGizmo -> Prop) :=
  forall (g : locGizmo), class ~~> g -> class g.

Lemma closure_induction (class : locGizmo -> Prop) :
  class (LocGizmo empty_gizmo) ->
  (forall g g', class g -> class g' -> class (LocGizmo (g (+) g'))) ->
  (forall {L} g (f : locs g ->> L), class g -> class (LocGizmo (g /~ f))) ->
  (forall {L} g (f : L >-> locs g), class g -> class (LocGizmo (g |_ f))) ->
  (forall {L} (g g' : gizmo L), class (LocGizmo g) -> g === g' -> class (LocGizmo g')) ->
  simulation_closed class.
Proof.
  unfold simulation_closed.
  intros.
  induct H4; eauto.
Qed.

Lemma closed_isomorphic : forall class (g g' : locGizmo),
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

Lemma simulates_more : forall (c c' : locGizmo -> Prop) g,
  c ~~> g ->
  (forall g' : locGizmo, c g' -> c' g') ->
  c' ~~> g.
Proof.
  eauto using simulates_trans.
Qed.

Lemma closed_intersect : forall c c',
  simulation_closed c ->
  simulation_closed c' ->
  simulation_closed (fun x => c x /\ c' x).
Proof.
  unfold simulation_closed;
  propositional;
  [ apply H | apply H0 ];
  eapply simulates_more;
  try apply H1;
  first_order.
Qed.


(* gadget classes *)

Definition unchanging (g : locGizmo) := g [] /\ forall X Y : traversal_seq (locs g), g X /\ g Y <-> g (X ++ Y).

Definition discrete (g : locGizmo) := g === discrete_on (locs g).
Definition indiscrete (g : locGizmo) := g === indiscrete_on (locs g).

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

Definition reversible (g : locGizmo) := forall (X Y : traversal_seq (locs g)),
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
  represents an 'implication property' 
  elements of imp_index_set are variables for traversal sequences
  given instantiations for these variables,
    imp_antecedents is some concatenations of them, and
    imp_consequent represents a concatenation of them and their reverses
*)
Record imp_prop_rep := ImpProp {
  imp_index_set : Set;
  imp_antecedents : list imp_index_set -> Prop;
  imp_consequent : list (maybe_reversed imp_index_set)
}.

(*
  the class represented: gadgets with the property that
  for any instantiation of the variables,
  if all of the antecedents are legal,
  then the consequent is legal
*)
Definition class_from_imp_rep (rep : imp_prop_rep) (g : locGizmo) : Prop := match rep with
  | ImpProp i antes conseq => forall (f : i -> traversal_seq (locs g)),
      (forall (ante : list i), antes ante -> g (concat (map f ante))) ->
      g (concat (map (mr_realize f) conseq))
  end.
(* this class should be closed if each variable appears exactly once in an antecedent [imp_prop_closed] *)
(* "at most once" should suffice, but the proof relies on them all occurring *)
(* any implication property should have a representation with each variable exactly once *)

(* g [] *)
Definition unchanging_imp_1 := ImpProp (Fin.t 0)
  (fun x => False)
  [].

(* g A -> g B -> g AB *)
Definition unchanging_imp_2 := ImpProp (Fin.t 2)
  (fun x => x = [Fin.F1] \/ x = [Fin.FS Fin.F1])
  [forwards _ Fin.F1; forwards _ (Fin.FS Fin.F1)].

(* g AB -> g A *)
Definition unchanging_imp_3 := ImpProp (Fin.t 2)
  (fun x => x = [Fin.F1; Fin.FS Fin.F1])
  [forwards _ Fin.F1].

(* g AB -> g B *)
Definition unchanging_imp_4 := ImpProp (Fin.t 2)
  (fun x => x = [Fin.F1; Fin.FS Fin.F1])
  [forwards _ (Fin.FS Fin.F1)].

(* g A -> g B -> g AA^B *)
Definition reversible_imp := ImpProp (Fin.t 2)
  (fun x => x = [Fin.F1] \/ x = [Fin.FS Fin.F1])
  [forwards _ Fin.F1; backwards _ Fin.F1; forwards _ (Fin.FS Fin.F1)].

Lemma reversible_equivalent : forall g, reversible g <-> class_from_imp_rep reversible_imp g.
Proof.
  unfold reversible; propositional; simplify.
  pose proof (H0 [Fin.F1]); simplify; propositional.
  pose proof (H0 [Fin.FS Fin.F1]); simplify; propositional.
  eauto.
  specialize (H (fun x => match x with
    | Fin.F1 => X
    | Fin.FS _ => Y
    end)).
  simplify.
  apply H.
  propositional; subst; simplify; assumption.
Qed.

(* g X -> g XX *)
Definition reusable_imp := ImpProp (Fin.t 1)
  (fun x => x = [Fin.F1])
  [forwards _ Fin.F1; forwards _ Fin.F1].

Lemma unchanging_characterization : forall g,
  unchanging g <-> exists (f : traversal (locs g) -> Prop), forall X, g X <-> Forall f X.
Proof.
  unfold unchanging; intro; split.
  propositional.
  
  exists (fun t => g [t]).
  propositional.
  induct X; constructor.
  apply H1 with (X := [a]) in H; propositional.
  apply IHX.
  apply H1 with (X := [a]) in H; propositional.

  induct H; eauto.
  apply H1 with (X := [x]) (Y := l); propositional.

  invert 1; propositional.
  specialize (H0 []).
  apply H0; eauto.

  apply H0.
  apply Forall_app.
  split; apply H0; assumption.

  1-2: apply H0; apply H0 in H; apply Forall_app in H; propositional.
Qed.

Lemma unchanging_closed : simulation_closed unchanging.
Proof.
  eapply closed_extensionality.
  apply unchanging_characterization.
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
    apply (H []); eauto.
    apply (H0 []); eauto.
    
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
    + induct X; constructor.
      rewrite cons_app_1 in H0.
      apply trcl_split in H0; first_order.
      invert H0.
      apply lift_split in H3; first_order; subst.
      exists x2; propositional.
      apply H, Forall_app in H4.
      propositional.
      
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
    + induct X; eauto;
      invert H0; first_order.
      enough (g []) by eauto.
      apply H; eauto.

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

Lemma unchanging_characterization_imp : forall g, unchanging g <-> 
  (
  class_from_imp_rep unchanging_imp_1 g /\
  class_from_imp_rep unchanging_imp_2 g /\
  class_from_imp_rep unchanging_imp_3 g /\
  class_from_imp_rep unchanging_imp_4 g
  ).
Proof.
  unfold unchanging; simplify; propositional.
  apply H1; split.
  specialize (H [Fin.F1]); simplify; propositional.
  specialize (H [Fin.FS Fin.F1]); simplify; propositional.
  
  1-2: specialize (H [Fin.F1; Fin.FS Fin.F1]); simplify; propositional; apply H1 in H2; propositional.
  
  apply H0 with (f := fun _ => []); propositional.
  specialize H with (f := fun x => match x with
    | Fin.F1 => X
    | Fin.FS _ => Y 
    end); simplify;
  apply H; propositional; subst; simplify; assumption.
  specialize H1 with (f := fun x => match x with
    | Fin.F1 => X
    | Fin.FS _ => Y 
    end); simplify;
  apply H1; propositional; subst; simplify; assumption.
  specialize H3 with (f := fun x => match x with
    | Fin.F1 => X
    | Fin.FS _ => Y 
    end); simplify;
  apply H3; propositional; subst; simplify; assumption.
Qed.

Lemma discrete_characterization : forall g,
  discrete g <-> forall X, g X <-> Forall (fun t => match t with Traversal a b => a=b end) X.
Proof.
  unfold discrete, identical.
  simplify.
  enough (forall X : traversal_seq (locs g),
      self_loop_closure (transitive_closure
              (fun x : traversal_seq (locs g) => x = [])) X <->
      Forall
        (fun t : traversal (locs g) => match t with
         | Traversal a b => a = b end) X) by first_order.
  propositional.
  - eapply sl_closure_minimal in H.
    eassumption.
    unfold self_loops; simplify.
    apply replace_decomp in H0; first_order; subst.
    apply Forall_app; apply Forall_app in H1; propositional.
    apply Forall_app; apply Forall_app in H2; propositional.
    eauto.
    intros.
    eapply tr_closure_minimal in H0.
    eassumption.
    unfold transitive; simplify.
    apply replace_decomp in H1; first_order; subst.
    apply Forall_app; apply Forall_app in H2; propositional.
    apply Forall_app; apply Forall_app in H3; propositional.
    invert H2; invert H7.
    eauto.
    propositional; subst; constructor.
  - eapply sl_closure_monotonic.
    apply TrClosureExtends.
    induct X; eauto.
    invert H; destruct a; subst.
    eauto.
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
    exists [] [].
    apply H; eauto.
    apply H0; eauto.
    constructor; eauto.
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
    induct X.
    enough (g []) by eauto.
    apply H; eauto.
    invert H0; destruct a; subst.
    pose proof (H_surj _ _ f exit); first_order; subst.
    invert H1.
    change (induced_image f g (lift_traversal_seq f (Traversal x x :: X0))).
    constructor.
    eapply Hsl; eauto.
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
  assert (indiscrete ~~> (LocGizmo (discrete_on (Fin.t 2)))).
  apply simulates_isomorphic with (g := LocGizmo (indiscrete_on (Fin.t 1) (+) indiscrete_on (Fin.t 1))).
  - apply Isomorphism with (f_iso := fun x => match x with
      | inl _ => Fin.F1
      | inr _ => Fin.FS Fin.F1
      end)
      (f'_iso := fun x => match x with
          | Fin.F1 => inl Fin.F1
          | Fin.FS _ => inr Fin.F1
          end);
    intros.
    cases l;
    rewrite (singleton t); equality.
    destruct (Fin_cases _ r); subst; simplify; eauto.
    invert H0.
    rewrite (singleton x); equality.
    
    pose proof (discrete_characterization (LocGizmo (discrete_on (Fin.t 2)))); simplify.
    assert (discrete
         {|
         locs := Fin.t 2;
         l_gizmo := discrete_on (Fin.t 2) |}).
    unfold discrete, identical.
    simplify; easy.
    rewrite H0 in H1.
    rewrite H1.
    clear.
    propositional.
    induct X.
    interleave_helper.
    invert H.
    propositional.
    invert H.
    cases a; cases entrance; cases exit; simplify; try discriminate.
    exists (Traversal t t0 :: X0) Y; interleave_helper.
    exists X0 (Traversal t t0 :: Y); interleave_helper.

    invert H.
    induct H2; subst; simplify; eauto;
    cases a; simplify; eauto.
  
  - apply SimulatesTensorProduct with
      (g := LocGizmo (indiscrete_on (Fin.t 1)))
      (g' := LocGizmo (indiscrete_on (Fin.t 1)));
    apply SimulatesSelf;
    unfold indiscrete, identical; simplify; easy.
  
  - apply H in H0.
    unfold indiscrete, identical in H0; simplify.
    specialize (H0 [Traversal Fin.F1 (Fin.FS Fin.F1)]).
    propositional.
    apply sl_closure_monotonic with (T' := fun x : traversal_seq (Fin.t 2) => x = []) in H0.

    apply sl_closure_minimal with (T' := fun x : traversal_seq (Fin.t 2) => Forall (fun t => match t with Traversal a b => a=b end) x) in H0.
    
    invert H0; discriminate.

    unfold self_loops; simplify.
    apply replace_decomp in H1; first_order; subst; simplify.
    apply Forall_app; apply Forall_app in H2; propositional; eauto.
    
    simplify; subst; constructor.

    clear; simplify.
    induct H; trivial.
    subst.
    induct H; eauto;
    apply app_eq_nil in x; propositional; subst; equality.
Qed.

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

Lemma imp_prop_closed : forall (imp_prop : imp_prop_rep),
  forall (s : imp_index_set imp_prop -> list (imp_index_set imp_prop)), 
    (forall (i : imp_index_set imp_prop), 
        imp_antecedents imp_prop (s i) /\
        InOnce i (s i) /\
        (forall (A : list (imp_index_set imp_prop)),
              imp_antecedents imp_prop A ->
              In i A <-> A = s i)) ->
  simulation_closed (class_from_imp_rep imp_prop).
Proof.
  intros.
  destruct imp_prop; unfold class_from_imp_rep; simplify.
  apply closure_induction; simplify; propositional.
  - specialize (H0 (fun x => restrict_l (f x))).
    specialize (H1 (fun x => restrict_r (f x))).

    exists 
      (concat (map (mr_realize (fun x : imp_index_set0 => restrict_l (f x))) imp_consequent0))
      (concat (map (mr_realize (fun x : imp_index_set0 => restrict_r (f x))) imp_consequent0)).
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
    
    assert (forall (i : imp_index_set0), interleaving (restrict_l (f i)) (restrict_r (f i)) (f i)).
      intro.
      specialize (H i); propositional.
      specialize (H2 (s i)); propositional.
      specialize (H5 (s i)); propositional.
      apply In_decomp in H2; first_order.
      rewrite H2 in H4.
      repeat rewrite map_app in H4.
      repeat rewrite concat_app in H4.
      invert H4; first_order.
      apply interleaving_app' in H8; first_order.
      apply interleaving_app' in H10; first_order.
      simplify.
      specialize (interleaving_restrict_l _ _ _ H12);
      specialize (interleaving_restrict_r _ _ _ H12);
      equality.

    clear H; clear H0; clear H1; clear H2.
    induct imp_consequent0; simplify.
    interleave_helper.
    apply interleaving_app.
    cases a; simplify; eauto.
    apply IHimp_consequent0; eauto.
  - (* seems to require choice: I need to pick a specific preimage (under f0 and trcl) of each variable's instatiation *)
    admit.
  - specialize (H0 (fun x => lift_traversal_seq f (f0 x))).
    assert (forall ante : list imp_index_set0,
        imp_antecedents0 ante ->
        g (concat (map (fun x : imp_index_set0 => lift_traversal_seq f (f0 x)) ante))).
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
  apply imp_prop_closed with (s := fun x => [x]).
  unfold reversible_imp; simplify; propositional.
  destruct (Fin_cases _ i); try equality.
  invert H.
  rewrite (singleton x); equality.
  
  all: subst; simplify; equality.
Qed.

(* todo: make a tactic for this *)
Lemma unchanging_closed' : simulation_closed unchanging.
Proof.
  eapply closed_extensionality.
  apply unchanging_characterization_imp.
  repeat apply closed_intersect.
  - apply imp_prop_closed with (s := fun _ => []).
    simplify.
    invert i.
  - apply imp_prop_closed with (s := fun x => [x]).
    simplify; propositional; subst.
    destruct (Fin_cases _ i); try equality.
    invert H; rewrite (singleton x); equality.
    all: simplify; equality.
  - apply imp_prop_closed with (s := fun _ => [Fin.F1; Fin.FS Fin.F1]).
    simplify; propositional; subst; try discriminate; simplify.
    destruct (Fin_cases _ i); try equality.
    invert H1; rewrite (singleton x) in H0; equality.
    destruct (Fin_cases _ i); try equality.
    invert H; rewrite (singleton x); equality.
  - apply imp_prop_closed with (s := fun _ => [Fin.F1; Fin.FS Fin.F1]).
    simplify; propositional; subst; try discriminate; simplify.
    destruct (Fin_cases _ i); try equality.
    invert H1; rewrite (singleton x) in H0; equality.
    destruct (Fin_cases _ i); try equality.
    invert H; rewrite (singleton x); equality.
Qed.

Corollary reusable_closed : simulation_closed (class_from_imp_rep reusable_imp).
Proof.
  apply imp_prop_closed with (s := fun x => [x]).
  unfold reusable_imp; simplify; propositional.
  rewrite (singleton i); equality.
  all: subst; simplify; equality.
Qed.