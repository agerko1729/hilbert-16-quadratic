import CoveBound261

/-! A compact minimizing argument gives a common
    terminal affine slice for all labels. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

namespace Fence
variable {L a d r R:ℝ}
theorem decrease_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : d<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t<f 0 := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => f 0-f t)
    (by rw [(hf.const_sub _).deriv];exact neg_pos.mpr hd) (sub_self _)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hg
  exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hg))))

theorem gradient (hb:Chart b) (hc: -L*room b<rise b ∧ rise b<L*(1+room b)):
    ∀ᶠ t in 𝓝[>] (0:ℝ),low L b<low L (down b t) ∧ top L (down b t)<top L b:=by
  have ht (k:ℝ):HasDerivAt (fun t:ℝ=>Real.exp (k*(down b t).1)) (Real.exp (k*b.1)*(-k)) 0:=by
    simp_rw [down_r]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub b.1).const_mul k).exp
  have hi:HasDerivAt (fun t=> -low L (down b t)) (-(rise b+L*room b)*Real.exp (-L*b.1)) 0:=by
    refine (((moves hb).fun_mul (ht (-L))).fun_neg).congr_deriv ?_
    simp only [comp_apply,down_begin];ring
  have hu:HasDerivAt (fun t=>top L (down b t)) ((rise b-L*(1+room b))*Real.exp (L*b.1)) 0:=by
    refine (((moves hb).const_add 1).fun_mul (ht L)).congr_deriv ?_
    simp only [comp_apply,down_begin];ring
  have hh:=decrease_zero hi (mul_neg_of_neg_of_pos (by linarith only [hc.1]) (Real.exp_pos _))
  have hv:=decrease_zero hu (mul_neg_of_neg_of_pos (sub_neg.mpr hc.2) (Real.exp_pos _))
  simpa only [neg_lt_neg_iff,down_begin] using hh.and hv
theorem land (hr:0<r) (hrb:r≤b.1) (hb:Chart b) (hf:Label f (map b)):
    ∃ y,Chart (r,y) ∧ Label f (map (r,y)):=by
  obtain ⟨L,hL⟩:=bound hr hb.1.1.2
  have ha:0<low L b:=mul_pos hb.room (Real.exp_pos _)
  let B:=Box r b.1 (low L b) (top L b) L
  let S:Set Plane:={w | w∈B ∧ Label f (map w)}
  have hk:IsCompact B:=compact
  have hp(w:Plane)(hw:w∈B):Chart w:=chart hr hb.1.1.2 ha hw
  have hs:S⊆B:=fun _ hw=>hw.1
  have ht:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro w hw
    have hh:=closure_minimal hs hk.isClosed hw
    exact ⟨hh,Label.limit (hp _ hh).1.plan_smooth.continuousAt ((mem_closure_iff_frequently.mp hw).mono fun _ h=>h.2)⟩
  have he:b∈S:=⟨(box_iff hb.1).mpr ⟨⟨hrb,le_rfl⟩,le_rfl,le_rfl⟩,hf⟩
  obtain ⟨w,hw,hm⟩:=(hk.of_isClosed_subset ht hs).exists_isMinOn ⟨_,he⟩ continuous_fst.continuousOn
  have hi:=hp _ hw.1
  obtain ⟨hv,hl,hu⟩:=(box_iff hi.1).mp hw.1
  rcases hv.1.eq_or_lt with he|he
  · rw [he];exact ⟨w.2,hi,hw.2⟩
  have h₁:=down_current hi
  have h₂:=gradient hi (hL w hv hi)
  have h₃:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (w.1-r):=Ioo_mem_nhdsGT (sub_pos.mpr he)
  obtain ⟨t,h₄,h₅,h₆,h₇⟩:=(h₃.and (h₂.and ((h₁.range'.filter_mono nhdsWithin_le_nhds).and (h₁.advance hw.2)))).exists
  have hv':(down w t).1∈Icc r b.1:=by rw [down_r];constructor <;> linarith only [hv.2,h₄.1,h₄.2]
  have hs':down w t∈S:=⟨(box_iff h₆.1).mpr ⟨hv',hl.trans h₅.1.le,h₅.2.le.trans hu⟩,h₇⟩
  have hz:w.1≤(down w t).1:=hm hs'
  rw [down_r] at hz
  exact ((sub_lt_self _ h₄.1).not_ge hz).elim
end Fence

end Chambers.Sct.Jump.Shoal.Cove
