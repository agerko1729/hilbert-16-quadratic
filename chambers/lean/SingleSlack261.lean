import SingleDepth261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Hub
variable {g j x y a X Y b d : ℝ}
def cut (j x d : ℝ) := 2-j-x+d
def rest (j x b d : ℝ) :=
  let Y := cut j x d
  let A := b/Y
  (Y-x)*(1+(A-1)*d/(d+x*(A+j-1)))

theorem Fill.rest (h : Fill g j x y a) (hd : y=cut j x d) :
    test j x y a=rest j x (a*y) d := by
  have hy := (h.l.trans h.r).ne'
  have hs : x+y+j-2=d := by unfold cut at hd;linarith only [hd]
  have hp := hs ▸ h.span
  have hq : 0<d+x*(a+j-1) := add_pos hp (mul_pos h.l (by linarith only [h.ht,h.pos]))
  have hv := add_pos zero_lt_one (mul_pos h.l h.z₀)
  unfold test Hub.rest
  dsimp only
  rw [←hd,mul_div_cancel_right₀ a hy]
  unfold z at hv ⊢
  rw [hs] at hv ⊢
  field_simp <;> ring

theorem slack (hj : 0<j) (hx : 0<x) (he : x<(2-j)/(2+j)) :
    cut j x 0-x<cap j x := by
  have ht : 0<2+j := by linarith only [hj]
  have hh := sq_pos_of_pos (sub_pos.mpr ((lt_div_iff₀ ht).mp he))
  unfold cut cap
  apply (lt_div_iff₀ (mul_pos (mul_pos (by norm_num) hj) hx)).mpr
  linarith only [hh]

theorem Fill.around (h : Fill g j x y a) (hx : x≤1-j) :
    ∃ X d,x<X ∧ X<1 ∧ 0<d ∧ cut j X d<1 ∧ ∀u∈Icc x X,
      u<cut j u d ∧ cut j u d<y ∧ Hub.rest j u (a*y) d<cap j u := by
  have hj := h.pos
  have ht : 0<2+j := by linarith only [hj]
  have ha : 1-j < (2-j)/(2+j) := (lt_div_iff₀ ht).mpr (by nlinarith only [sq_pos_of_pos hj])
  obtain ⟨X,hX,hk⟩ := exists_between ha
  have hg : X<1 := hk.trans ((div_lt_one ht).mpr (by linarith only [hj]))
  have hn : ∀ᶠ d in 𝓝 (0:ℝ),∀u∈Icc x X,
      u<cut j u d ∧ cut j u d<y ∧ Hub.rest j u (a*y) d<cap j u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have h' := h.l.trans_le hu.1
    have hb := hu.2.trans_lt hk
    have hc : u<cut j u 0 := by
      unfold cut
      linarith only [(lt_div_iff₀ ht).mp hb,mul_pos h' hj]
    have hd : cut j u 0<y := by unfold cut;linarith only [h.span,hu.1]
    have he : 1<a*y/cut j u 0 := (one_lt_div (h'.trans hc)).mpr
      (hd.trans (lt_mul_of_one_lt_left ((h'.trans hc).trans hd) h.ht))
    have hf : 0+u*(a*y/cut j u 0+j-1)≠0 := by
      have hp := mul_pos h' (show 0<a*y/cut j u 0+j-1 by linarith only [he,hj])
      linarith only [hp]
    have hs : Hub.rest j u (a*y) 0<cap j u := by simpa [Hub.rest] using slack hj h' hb
    have hw := (h'.trans hc).ne'
    have hz : 4*j*u≠0 := by positivity
    have h₁ : ContinuousAt (fun w:ℝ × ℝ => cut j w.2 w.1) (0,u) := by unfold cut;fun_prop
    have h₂ : ContinuousAt (fun w:ℝ × ℝ => Hub.rest j w.2 (a*y) w.1) (0,u) := by
      unfold Hub.rest;dsimp;fun_prop (disch := assumption)
    have h₃ : ContinuousAt (fun w:ℝ × ℝ => cap j w.2) (0,u) := by unfold cap;fun_prop (disch := exact hz)
    exact (continuousAt_snd.eventually_lt h₁ hc).and ((h₁.eventually_lt_const hd).and (h₂.eventually_lt h₃ hs))
  have hh : ∀ᶠ d in 𝓝 (0:ℝ),cut j X d<1 :=
    (show Continuous (cut j X) by unfold cut;fun_prop).continuousAt.eventually_lt_const (by unfold cut;linarith only [hX])
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  obtain ⟨d,hd,hu,hw⟩ := (hv.and ((hh.and hn).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨X,d,hx.trans_lt hX,hg,hd,hu,hw⟩
end Chambers.Flank.Hub