import InletIce261

/-! An inward return deformation preserves the exterior
    repelling sign in the negative-trace region. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
theorem last (he:vel f 0=0) (hxy:x<y) (hx:D (f,x)≤0) (hy:0<D (f,y))
    (hh:∀z∈Icc x y,Ready (f,z)):∃z,Red f z:=by
  let d:=fun z:ℝ=>D (f,z)
  have hc:ContinuousOn d (Icc x y):=fun z hz=>
    ((regular (hh z hz) he).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let S:=Icc x y∩d ⁻¹' Iic 0
  have hs:IsClosed S:=hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨z,hz,hg⟩:=(isCompact_Icc.of_isClosed_subset hs inter_subset_left).exists_isGreatest
    (show S.Nonempty from ⟨x,⟨le_rfl,hxy.le⟩,hx⟩)
  have hu:z<y:=hz.1.2.lt_of_ne (by rintro rfl;exact hy.not_ge hz.2)
  have hi:∀ᶠ w in 𝓝[>] z,0<D (f,w):=(show ∀ᶠ w in 𝓝[>] z,w∈Ioo z y from Ioo_mem_nhdsGT hu).mono
    (fun w hw=>lt_of_not_ge fun hk=>hw.1.not_ge (hg ⟨⟨hz.1.1.trans hw.1.le,hw.2.le⟩,hk⟩))
  have h₀:Tendsto d (𝓝[>] z) (𝓝 (d z)):=((regular (hh _ hz.1) he).1.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨z,⟨hh _ hz.1,le_antisymm hz.2 (ge_of_tendsto h₀ (hi.mono fun _ h=>h.le))⟩,hi⟩
theorem Red.test (h:Red f x) (he:vel f 0=0):∀ᶠ u:Base in 𝓝 (f,x),vel u.1 0=0 → D u≤0 → ∃y,Red u.1 y:=by
  obtain ⟨A,hA,B,hB,hg⟩:=mem_nhds_prod_iff.mp (regular h.1.1 he).2
  obtain ⟨l,r,hr,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨z,hz,hp⟩:=((show ∀ᶠ z in 𝓝[>] x,z∈Ioo x r from Ioo_mem_nhdsGT hr.2).and h.2).exists
  have hR:Ready (f,z):=hg (show (f,z)∈A ×ˢ B from ⟨mem_of_mem_nhds hA,hh ⟨hr.1.trans hz.1,hz.2⟩⟩)
  have hc:ContinuousAt (fun v:Base=>D (v.1,z)) (f,x):=
    (regular hR he).1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
  filter_upwards [hc.eventually_const_lt hp,prod_mem_nhds hA (Ioo_mem_nhds hr.1 hz.1)] with u hu hw heq hD
  exact last heq hw.2.2 hD hu (fun y hy=>hg (show (u.1,y)∈A ×ˢ B from
    ⟨hw.1,hh ⟨hw.2.1.trans_le hy.1,hy.2.trans_lt hz.2⟩⟩))
end Hit
namespace Sheet
variable {F:ℝ→Steps} {r b:ℝ}
theorem Cold.continues (h:Cold (F r)) (hc:Continuous F) (hd:Push F r):
    ∀ᶠ t in 𝓝[>] r,Cold (F t):=by
  obtain ⟨x,hg'⟩:=h.2
  have hx:=hg'.1
  obtain ⟨g,hg,hee⟩:=hd
  obtain ⟨b,hb⟩:=hee x hx
  let H:=fun u:ℝ=>(out (F u),x+(u-r)*b)
  have h₀:H r=(out (F r),x):=by simp [H]
  have hH:HasDerivAt H (g,b) r:=by
    have hd:HasDerivAt (fun u:ℝ=>x+(u-r)*b) b r:=by simpa using (((hasDerivAt_id' r).sub_const r).mul_const b).const_add x
    exact hg.prodMk hd
  have he:=((F r).1.mark (F r).2).1
  have hD:HasDerivAt (Hit.D ∘ H) _ r:=(Hit.regular hx.1 he).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq r hH h₀.symm
  have hh:∀ᶠ t in 𝓝[>] r,0< -(Hit.D (H t)):=(rising_sign (hD.neg.deriv.symm ▸ neg_pos.mpr hb) (by simp [h₀,hx.2])).1
  have hm:∀ᶠ t in 𝓝 r,vel (H t).1 0=0 → Hit.D (H t)≤0 → ∃x,Hit.Red (H t).1 x:=by
    apply hH.continuousAt.eventually (p:=fun v:Hit.Base=>vel v.1 0=0 → Hit.D v≤0 → ∃x,Hit.Red v.1 x)
    rw [h₀]
    exact Hit.Red.test hg' he
  have hw:∀ᶠ t in 𝓝 r,(F t).2^2<4*(F t).1.Δ:=
    (hc.snd.pow 2).continuousAt.eventually_lt (continuous_const.mul (cΔ.comp hc.fst)).continuousAt h.1
  filter_upwards [hh,hm.filter_mono nhdsWithin_le_nhds,hw.filter_mono nhdsWithin_le_nhds] with t ht hm hw
  exact ⟨hw,hm ((F t).1.mark (F t).2).1 (neg_pos.mp ht).le⟩
theorem Cold.ride (h:Cold (F 0)) (hc:Continuous F) (hb:0≤b)
    (hk:∀t∈Icc 0 b,Cool (F t)) (hd:∀t∈Icc 0 b,Cold (F t) → Push F t):Cold (F b):=by
  let W:Set ℝ:=F ⁻¹' closure (Frigid 0)
  have he:0∈W:=subset_closure (h.frigid (hk 0 ⟨le_rfl,hb⟩))
  obtain ⟨v,hv,hm⟩:=(isCompact_Icc.inter_right (isClosed_closure.preimage hc)).exists_isGreatest
    (show (Icc 0 b∩W).Nonempty from ⟨0,⟨le_rfl,hb⟩,he⟩)
  have hw:Cold (F v):=(hk _ hv.1).closed hv.2
  rcases hv.1.2.eq_or_lt with e|e
  · exact e ▸ hw
  obtain ⟨s,hs,hh⟩:=((show ∀ᶠ s in 𝓝[>] v,s∈Ioo v b from Ioo_mem_nhdsGT e).and
    (hw.continues hc (hd _ hv.1 hw))).exists
  have hi:s∈Icc 0 b:=⟨hv.1.1.trans hs.1.le,hs.2.le⟩
  exact ((hm ⟨hi,subset_closure (hh.frigid (hk _ hi))⟩).not_gt hs.1).elim
end Sheet
end Chambers.Sct.Inlet
