import InletHeat261

/-! A decreasing return at each closed launch suffices for
    persistence along the whole deformation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {F:ℝ→Steps} {r b:ℝ}
def Push (F:ℝ→Steps) (r:ℝ):=∃g,HasDerivAt (out ∘ F) g r ∧ ∀x,Hit.Root (out (F r)) x →
    ∃y,fderiv ℝ Hit.D (out (F r),x) (g,y)<0
theorem Warm.continues (h:Warm (F r)) (hc:Continuous F) (hk:Hot (F r)) (hd:Push F r):
    ∀ᶠ t in 𝓝[>] r,Warm (F t):=by
  obtain ⟨x,hx,_⟩:=h.2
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
  have hm:∀ᶠ t in 𝓝 r,vel (H t).1 0=0 → Hit.D (H t)≤0 → ∃x,Hit.Down (H t).1 x:=by
    apply hH.continuousAt.eventually (p:=fun v:Hit.Base=>vel v.1 0=0 → Hit.D v≤0 → ∃x,Hit.Down v.1 x)
    rw [h₀]
    exact Hit.Root.test hx h.1.le (Hit.strong hk.2.2.1 h.1)
  have hw:∀ᶠ t in 𝓝 r,(F t).2^2<4*(F t).1.Δ:=
    (hc.snd.pow 2).continuousAt.eventually_lt (continuous_const.mul (cΔ.comp hc.fst)).continuousAt h.1
  filter_upwards [hh,hm.filter_mono nhdsWithin_le_nhds,hw.filter_mono nhdsWithin_le_nhds] with t ht hm hw
  exact ⟨hw,hm ((F t).1.mark (F t).2).1 (neg_pos.mp ht).le⟩
theorem Warm.ride (h:Warm (F 0)) (hc:Continuous F) (hb:0≤b)
    (hk:∀t∈Icc 0 b,Hot (F t)) (hd:∀t∈Icc 0 b,Warm (F t) → Push F t):Warm (F b):=by
  let W:Set ℝ:=F ⁻¹' closure {z|Hot z ∧ Warm z}
  have he:0∈W:=subset_closure ⟨hk 0 ⟨le_rfl,hb⟩,h⟩
  obtain ⟨v,hv,hm⟩:=(isCompact_Icc.inter_right (isClosed_closure.preimage hc)).exists_isGreatest
    (show (Icc 0 b∩W).Nonempty from ⟨0,⟨le_rfl,hb⟩,he⟩)
  have hw:Warm (F v):=(hk _ hv.1).closed hv.2
  rcases hv.1.2.eq_or_lt with e|e
  · exact e ▸ hw
  obtain ⟨s,hs,hh⟩:=((show ∀ᶠ s in 𝓝[>] v,s∈Ioo v b from Ioo_mem_nhdsGT e).and
    (hw.continues hc (hk _ hv.1) (hd _ hv.1 hw))).exists
  have hi:s∈Icc 0 b:=⟨hv.1.1.trans hs.1.le,hs.2.le⟩
  exact ((hm ⟨hi,subset_closure ⟨hk _ hi,hh⟩⟩).not_gt hs.1).elim
end Sheet
end Chambers.Sct.Inlet
