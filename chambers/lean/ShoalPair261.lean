import ShoalBias261

/-! Two prescribed changes of sign preclude contact even in a split well. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open One.Stable Restoration
namespace Frame
variable (h : Frame v a)
include h
theorem at_ray (hx : HasRay (decode v).field (a v) x) : AnalyticAt ℝ (D a) (x,v) ∧
    ∀ᶠ u in 𝓝 (x,v),HasRay (decode u.2).field (a u.2) u.1 :=
  Ascend.regular_ray (Jump.smooth h.q) h.smooth hx h.zero
theorem at_hit (hx : Hit a v x) : AnalyticAt ℝ (D a) (x,v):=(h.at_ray hx.ray).1
theorem good (hx : Hit a v x) : a v∈(decode v).field.good :=
  enclosed_good hx.surrounds h.zero
theorem at_slope (hx : Hit a v x) : AnalyticAt ℝ (dr a) (x,v):=by
  have hd:=(h.at_hit hx).fderiv
  exact (hd.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem regular (hn : ∀ x,¬Unit a v x) : F v∈U:=by
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact h.toPeak.finite h.strong h.wet he
  · exact infinite_good h.range he
  swap;exact h.safe he
  apply Capture.nonneutral_of_hyperbolic _ he
  intro G hp
  have hs:=h.toPeak.surrounds G hp
  change (decode v).field.PeriodicOrbit G at hp
  obtain ⟨u,_,hu,he⟩ := launches hp hs
  have hr:=disk_return hp hs h.zero (horiz _) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hp hs h.zero (horiz _) hu (he true)
  have hx : Hit a v (u true):=⟨h.zero,h.height,hr,hv⟩
  have hne : dr a (u true,v)≠0:= fun hg=>hn _ ⟨hx,hg⟩
  rw [dr_eq (h.at_hit hx).differentiableAt,delta_eq hr h.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit h.zero hv
  have hmem : launch (a v) (u true)∈Γ∩markRay (a v) := hΓ.symm ▸ mem_singleton _
  rw [hp.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩
theorem danger (he : F v∉U) : ∃ x,Unit a v x:=by
  by_contra! hn
  exact he (h.regular hn)
theorem tangent (hx : Unit a v x) : neutral (F v):=by
  obtain ⟨hz,he⟩:=hx
  rw [dr_eq (h.at_hit hz).differentiableAt,delta_eq hz.ray h.zero,sub_eq_zero] at he
  obtain ⟨G,_,hr⟩:=hz.ray.orbit h.zero hz.fix
  exact (Chambers.Return.neutral_iff_return _).mpr ⟨_,_,_,hr,he⟩

theorem need (k : Fixed v) (u : Unit a v x) : (decode v).admissible:=
  (h.toPeak.need h.strong k u).1
theorem bound (k : Fixed v) (u : Unit a v x) (hL : 0<y) (hz : Hit a v z) (hle : y≤z) :
    ∃ L R,L<y ∧ z<R ∧ ¬ FourCountingMultiplicity (scalar a v) L R:=by
  have hp:=h.need k u
  obtain ⟨L,R,h₁,hl,hr,hleft,hright,hret⟩:=Ascend.sink_window hz h.tr_neg hL hle
  have ht : ∀ x∈Icc L R,HasRay (decode v).field (a v) x:=fun x hx=>hret x ⟨h₁.trans_le hx.1,hx.2⟩
  exact ⟨L,R,hl,hr,Ascend.sink_bound (.inl hp) ⟨h.good hz,h.tr_neg⟩ h.height ht hleft hright
    (fun _ u=>Ascend.sink_cubic hp k.2 ⟨h.good hz,h.tr_neg⟩ h.height (ht _ (Ioo_subset_Icc_self u.1.1.1)) u)⟩
theorem guarded (k : Fixed v) (u : Unit a v x) (hf : Hit a v y) (hne : x≠y) :
    iteratedDeriv 2 (scalar a v) x≠0 ∧ dr a (y,v)≠0:=by
  have hb : Hit a v (max x y):=by rcases max_choice x y with he|he <;>rw [he];exact u.1;exact hf
  obtain ⟨l,r,hl,hr,ht⟩:=h.bound k u (lt_min u.1.ray.pos hf.ray.pos) hb min_le_max
  have hx : Neutral (scalar a v) l r x:=⟨⟨⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hr⟩,
    sub_eq_zero.mpr u.1.fix⟩,(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2⟩
  have hy : ZeroAt (scalar a v) l r y:=⟨⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hr⟩,sub_eq_zero.mpr hf.fix⟩
  refine ⟨fun he=>ht (.inr (.inr (.inr (.inl ⟨x,y,hne,⟨hx,he⟩,hy⟩)))),fun hd=>?_⟩
  have hz : Neutral (scalar a v) l r y:=⟨hy,(dr_eq (h.at_hit hf).differentiableAt).symm.trans hd⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ht (.inr (.inr (.inl ⟨x,y,h,hx,hz⟩)))
  exact ht (.inr (.inr (.inl ⟨y,x,h,hz,hx⟩)))
theorem unit_unique (k : Fixed v) (u : Unit a v x) (w : Unit a v y) : x=y:=by
  by_contra hn
  exact (h.guarded k u w.1 hn).2 w.2
theorem no_more (k : Fixed v) (u : Unit a v x) (w : Hit a v y) (t : Hit a v z) (hy : y<z) : x=y ∨ x=z:=by
  have hp:=h.need k u
  have hd:=(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2
  rcases lt_trichotomy x y with h₁|h₁|h₁
  · let s : Ascend.Stack (decode v) (a v):=⟨x,y,z,h₁,hy,u.1,w,t,h.tr_neg.ne⟩
    exact ((s.medium_slopes h.range hp k.2).1.ne' hd).elim
  · exact .inl h₁
  rcases lt_trichotomy x z with h₂|h₂|h₂
  · let s : Ascend.Stack (decode v) (a v):=⟨y,x,z,h₁,h₂,w,u.1,t,h.tr_neg.ne⟩
    exact ((s.medium_slopes h.range hp k.2).2.1.ne hd).elim
  · exact .inr h₂
  let s : Ascend.Stack (decode v) (a v):=⟨y,z,x,hy,h₂,w,t,u.1,h.tr_neg.ne⟩
  exact ((s.medium_slopes h.range hp k.2).2.2.ne' hd).elim
end Frame
namespace Frame
variable (h : Frame v a)
variable {l r t:ℝ}
include h
theorem rival (k : Fixed v) (u : Unit a v x) (w : Hit a v y) (t : Hit a v z) (hyw : x≠y) :
    z=x ∨ z=y:=by
  rcases lt_trichotomy z y with ht|ht|ht
  · exact .inl ((h.no_more k u t w ht).resolve_right hyw).symm
  · exact .inr ht
  exact .inl ((h.no_more k u w t ht).resolve_left hyw).symm
theorem pair_free (k : Fixed v) (hh : window a v l r) (ht : t∈Ioo l r)
    (hl : D a (l,v)<0) (hp : 0<D a (t,v)) (hr : D a (r,v)<0) : F v∈U :=by
  let f:=scalar a v
  have hb (y : ℝ) (hy : y∈Icc l r) (hz : f y=0):Hit a v y:=⟨h.zero,h.height,hh y hy,sub_eq_zero.mp hz⟩
  have hc : ContinuousOn f (Icc l r):=fun y hy=>
    (((hh y hy).regular h.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hi : Icc l t⊆Icc l r:=Icc_subset_Icc_right ht.2.le
  have hj : Icc t r⊆Icc l r:=Icc_subset_Icc_left ht.1.le
  obtain ⟨x,hx,hzx⟩:=intermediate_value_Ioo ht.1.le (hc.mono hi) ⟨hl,hp⟩
  obtain ⟨y,hy,hzy⟩:=intermediate_value_Ioo' ht.2.le (hc.mono hj) ⟨hr,hp⟩
  have ax:=hb x (hi (Ioo_subset_Icc_self hx)) hzx
  have ay:=hb y (hj (Ioo_subset_Icc_self hy)) hzy
  have hxy:=hx.2.trans hy.1
  apply h.regular
  intro z u
  have hd : deriv f z=0:=(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2
  rcases h.no_more k u ax ay hxy with he|he
  · subst z
    apply (h.guarded k u ay hxy.ne).1
    apply uphill (hc.mono hi) hx hl hp hzx hd
    intro w hw hz
    exact (h.rival k u ay (hb w (hi (Ioo_subset_Icc_self hw)) hz) hxy.ne).resolve_right (hw.2.trans hy.1).ne
  subst z
  apply (h.guarded k u ax hxy.ne').1
  apply downhill (hc.mono hj) hy hp hr hzy hd
  intro w hw hz
  exact (h.rival k u ax (hb w (hj (Ioo_subset_Icc_self hw)) hz) hxy.ne').resolve_right (hx.2.trans hw.1).ne'
end Frame

end Chambers.Sct.Jump.Shoal
