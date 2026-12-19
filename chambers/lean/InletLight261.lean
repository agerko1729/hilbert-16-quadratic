import InletTrough261

/-! Two hyperbolic returns force an exterior repelling
    sign, whether or not their individual signs are known. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
theorem Root.signed (h:Root (a.F t) x) (hf:a.F t∈U):
    Red (a.F t) x ∨ (∀ᶠ s in 𝓝[>] x,D (a.F t,s)<0) ∧ (∀ᶠ s in 𝓝[<] x,0<D (a.F t,s)):=by
  let d:=FourCycles.Confinement.delta (field (a.F t)) 0
  have h₀:d x=0:=h.2
  have hd:deriv d x≠0:=by
    have he:=(field_eval _ _).trans (a.mark t).1
    have hr:FourCycles.Confinement.HasRay (field (a.F t)) 0 x:=h.1
    obtain ⟨G,_,hP⟩:=hr.orbit he (sub_eq_zero.mp h.2)
    unfold d;rw [FourCycles.Confinement.delta_eq hr he,sub_ne_zero]
    exact fun e=>nonneutral hf (Return.unit_implies_neutral hP e)
  rcases lt_or_gt_of_ne hd with he|he
  · have hh:=rising_sign ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.neg.deriv.symm ▸ neg_pos.mpr he) (by simp [h₀])
    exact .inr ⟨hh.1.mono (fun _ h=>neg_pos.mp h),hh.2.mono (fun _ h=>neg_neg_iff_pos.mp h)⟩
  exact .inl ⟨h,(rising_sign he h₀).1⟩
theorem ordered_red (ha:a.Valid) (ht:t∈ha.route.interval) (hf:a.F t∈U)
    (h:Root (a.F t) x) (k:Root (a.F t) y) (he:x<y):∃z,Red (a.F t) z:=by
  rcases h.signed hf with hm|hm
  · exact ⟨_,hm⟩
  rcases k.signed hf with hn|hn
  · exact ⟨_,hn⟩
  obtain ⟨s,hs,hD⟩:=((show ∀ᶠ z in 𝓝[>] x,z∈Ioo x y from Ioo_mem_nhdsGT he).and hm.1).exists
  obtain ⟨t',ht',hE⟩:=((show ∀ᶠ z in 𝓝[<] y,z∈Ioo s y from Ioo_mem_nhdsLT hs.2).and hn.2).exists
  exact last (a.mark _).1 ht'.1 hD.le hE (fun z hz=>k.shelf (ha.narrow ht).le _
    ⟨(h.radius.trans hs.1).trans_le hz.1,hz.2.trans ht'.2.le⟩)
end Hit
namespace Sheet
variable {a:Sheet}
def Alive (a:Sheet) (t:ℝ):=t∈Ioo 0 a.cap ∧ a.F t∈U ∧ (sizes (a.F t) 0).2=2
theorem Alive.both (h:a.Alive t) (v:a.Valid):Warm (a,t) ∧ Cold (a,t):=by
  obtain ⟨ht,hf,hn⟩:=h
  obtain ⟨G,H,hg,hgs,hh,hhs,hne⟩:=Spoke.by_count hn
  obtain ⟨x,h⟩:=v.route.crossing ht hg hgs
  obtain ⟨y,k⟩:=v.route.crossing ht hh hhs
  refine ⟨warm v ⟨x,_,h⟩,v.narrow ht,?_⟩
  have a' := (Hit.periodic (v.narrow ht).le h.positive hg h.rim.1).1
  have b' := (Hit.periodic (v.narrow ht).le k.positive hh k.rim.1).1
  rcases lt_trichotomy y x with he|he|he
  · exact Hit.ordered_red v ht hf b' a' he
  · subst y;exact (hne (hg.eq_of_mem hh h.rim.1 k.rim.1)).elim
  exact Hit.ordered_red v ht hf a' b' he
theorem Alive.changed (h:a.Alive t) (v:a.Valid) (k:a.Inner) (hf:JoinedIn U f (a.F t))
    (hs:a.σ t≠0) (hu:a.atTrace a.u t≠0) (hv:a.atTrace a.v t≠0):Bay f ∨ Ridge f:=by
  obtain ⟨hw,hc⟩:=h.both v
  rcases lt_or_gt_of_ne hs with hs|hs
  · rcases lt_or_gt_of_ne hu with ht|ht
    · exact (hc.exclude ⟨v,k,h.1.1,.inr ⟨hs,ht⟩⟩).elim
    have hh:a.Seat t:=⟨v,k,h.1.1.le,hs⟩
    have hg:Dock (a,t) f:=⟨hh,(hh.start h.1 h.2.1 h.2.2).prepend hf⟩
    exact .inl (hg.thaws ht ((Hit.seen v h.1).mpr hw.2))
  rcases lt_or_gt_of_ne hv with ht|ht
  · exact (hc.exclude ⟨v,k,h.1.1,.inl ⟨hs,ht⟩⟩).elim
  have hh:High (a,t):=⟨v,k,h.1.1,hs,ht⟩
  have ho:=Route.ok_of_count (L:=v.route) h.1 h.2.1 h.2.2
  exact .inr (hh.coast ⟨v,(ho.chosen h.2.1).prepend hf⟩ hw)
end Sheet
end Chambers.Sct.Inlet
