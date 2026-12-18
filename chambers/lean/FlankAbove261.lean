import FlankRate261
open Set FourCycles
noncomputable section
namespace ChamberInputs.Flank
variable {p : DoubleParams} {a b c m y : ℝ}

theorem Four.sign_high (h : Four p a b c m) (hp : p.regular) (hq : p.q<0) (hC : p.C<0)
    (hm : p.K<m) (hc : 1<c) (ha : 0<a) (hb : 0<b)
    (ha' : a<y) (hb' : b<y) (hc' : c<y) (he : p.D y<0) : 0<p.slope y*p.A y := by
  have hy := ha.trans ha'
  have hx := hc.trans hc'
  have h₀ : p.k/y>0 := div_pos (by unfold DoubleParams.k;linarith only [hq]) hy
  have h₁ : 0<speed a 0 y := by unfold speed;rw [sub_zero,sub_zero];positivity
  have h₂ : 0<speed b 0 y := by unfold speed;rw [sub_zero,sub_zero];positivity
  have h₃ : 0<speed c 1 y := by unfold speed;positivity
  have hv := he
  rw [h.value (i:=1) (j:=p.K) (fun _ => rfl) hy] at hv
  unfold factor at hv
  simp only [Pi.mul_apply] at hv
  have hs := p.S_pos hy
  have hr : p.C*p.S y*ratio a 0 y*ratio b 0 y*ratio c 1 y < 0 := by
    unfold ratio
    simp only [sub_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hC hs) (by positivity)) (by positivity)) (by positivity)
  have ht := pos_of_mul_neg_right hv hr.le
  have h₄ : 0<speed m p.K y := div_pos (sub_pos.mpr hm) (mul_pos_iff.mpr (div_pos_iff.mp ht))
  exact h.down hp (i:=1) (j:=p.K) (fun _ => rfl) hy
    (mul_neg_of_neg_of_pos he (by unfold sum;positivity))

theorem above (g : DoubleParams.Graph p m) (hp : p.regular) (hq : p.q<0) (hC : p.C<0)
    (hm : p.K<m) (hc : c∈Ioo 1 p.K) (hu : 0<p.U)
    (hr : p.R c=0) (hs : p.R m=0) : 0<g.exponent := by
  have hg : c<g.l := by
    by_contra! he
    exact (g.below _ ⟨he,hc.2.trans hm⟩).ne' hr
  have hl := hc.1.trans hg
  have hh : g.High g.l := by
    rcases g.activity hp.1 with h|h
    · exact (hl.not_gt h.1).elim
    exact ⟨h.1,h.2,hl.le,le_rfl,g.Il⟩
  obtain ⟨a,ha,ha'⟩ := Other.small hp hq hu
  have hac := ha.2.trans_lt hc.1
  have hcm := hc.2.trans hm
  obtain ⟨b,hb,h⟩ := four hp (mul_pos_of_neg_of_neg hq hC) ha.1 (ha.1.trans hac)
    ((ha.1.trans hac).trans hcm) hac.ne (hac.trans hcm).ne hcm.ne ha' hr hs
  have hv : b<g.l := by
    have he : 0<g.l^2*p.R g.l := mul_pos (sq_pos_of_pos g.lp) (g.below _ ⟨le_rfl,g.mark.1⟩)
    rw [h.eval g.lp.ne'] at he
    apply sub_pos.mp
    apply pos_of_mul_neg_right _ (mul_neg_of_neg_of_pos hC (sub_pos.mpr (hac.trans hg))).le
    exact neg_of_mul_neg_left (neg_of_mul_pos_left he (sub_neg.mpr g.mark.1).le) (sub_pos.mpr hg).le
  have hd {z : ℝ} (hz : z∈Ioo g.l p.K) : p.D z<0 :=
    mul_neg_of_pos_of_neg (p.S_pos (g.lp.trans hz.1)) (div_neg_of_pos_of_neg
      (g.below _ ⟨hz.1.le,hz.2.trans hm⟩) (p.A_middle ⟨hl.trans hz.1,hz.2⟩))
  have hi {z : ℝ} (hz : g.l<z) (he : p.D z<0) :=
    h.sign_high hp hq hC hm hc.1 ha.1 hb (hac.trans (hg.trans hz)) (hv.trans hz) (hg.trans hz) he
  have hf {z : ℝ} (hz : z∈Ioo g.l p.K) : p.slope z<0 :=
    neg_of_mul_pos_left (hi hz.1 (hd hz)) (p.A_middle ⟨hl.trans hz.1,hz.2⟩).le
  apply sub_pos.mpr
  refine hh.repels_of_contacts hp (fun z hz => (hf hz).trans (by norm_num)) ?_
  intro z hz u hv _ he
  exact (hf hz).trans (pos_of_mul_pos_left (hi ((hz.1.trans hz.2).trans hv.1) (he ▸ hd hz))
    (p.A_high hp.1 hv.1).le)
end ChamberInputs.Flank