import FlankRate261
open Set FourCycles
noncomputable section
namespace ChamberInputs.Flank
variable {p : DoubleParams} {a b c m y : ℝ}

theorem Four.sign_low (h : Four p a b c m) (hp : p.regular) (hq : 1<p.q) (hC : 0<p.C)
    (hm : m<1) (hc : c<p.K) (hy : 0<y) (ha : y<a) (hb : y<b) (hc' : y<c)
    (he : 0<p.D y) : 0<p.slope y*p.A y := by
  have hx := hc'.trans hc
  have h₀ : p.k/y<0 := div_neg_of_neg_of_pos (sub_neg.mpr hq) hy
  have h₁ {v : ℝ} (hv : y<v) : speed v 0 y<0 := by
    unfold speed;rw [sub_zero,sub_zero]
    exact div_neg_of_pos_of_neg (hy.trans hv) (mul_neg_of_neg_of_pos (sub_neg.mpr hv) hy)
  have h₃ : speed c p.K y<0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hc) (mul_pos_of_neg_of_neg (sub_neg.mpr hc') (sub_neg.mpr hx))
  have hi : ∀x,p.A x=(x-p.K)*(x-1) := fun _ => mul_comm _ _
  have hv := he
  rw [h.value hi hy] at hv
  unfold factor at hv
  simp only [Pi.mul_apply] at hv
  have hr : 0<p.C*p.S y*ratio a 0 y*ratio b 0 y*ratio c p.K y := by
    unfold ratio
    simp only [sub_zero]
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hC (p.S_pos hy))
      (div_neg_of_neg_of_pos (sub_neg.mpr ha) hy)) (div_neg_of_neg_of_pos (sub_neg.mpr hb) hy))
      (div_pos_of_neg_of_neg (sub_neg.mpr hc') (sub_neg.mpr hx))
  have ht := pos_of_mul_pos_right hv hr.le
  have h₄ : speed m 1 y<0 := div_neg_of_neg_of_pos (sub_neg.mpr hm) (mul_pos_iff.mpr (div_pos_iff.mp ht))
  exact h.down hp hi hy (mul_neg_of_pos_of_neg he (by unfold sum;linarith only [h₀,h₁ ha,h₁ hb,h₃,h₄]))

theorem below (g : DoubleParams.Graph p m) (hp : p.regular) (hq : 1<p.q) (hC : 0<p.C)
    (hm : m<1) (hc : c∈Ioo 1 p.K) (hu : 0≤p.V)
    (hr : p.R c=0) (hs : p.R m=0) : 0<g.exponent := by
  have hg : g.h<c := by
    by_contra! he
    exact (g.above _ ⟨hm.trans hc.1,he⟩).ne hr
  have hl := hg.trans hc.2
  have hh : g.Low g.h := by
    rcases g.activity hp.1 with h|h
    · exact ⟨h.1,h.2,hl.le,le_rfl,g.Ih⟩
    exact (hl.not_gt h.2).elim
  obtain ⟨a,ha,ha'⟩ := Other.large hp hC hu
  have hac := hc.2.trans_le ha
  have hcm := hm.trans hc.1
  have hmp := g.lp.trans g.mark.1
  have hh' := hmp.trans g.mark.2
  obtain ⟨b,hb,h⟩ := four hp (mul_pos (zero_lt_one.trans hq) hC) ((hmp.trans hcm).trans hac)
    (hmp.trans hcm) hmp hac.ne' (hcm.trans hac).ne' hcm.ne' ha' hr hs
  have hv : g.h<b := by
    have he := mul_neg_of_pos_of_neg (sq_pos_of_pos hh') (g.above _ ⟨g.mark.2,le_rfl⟩)
    rw [h.eval hh'.ne'] at he
    apply sub_neg.mp
    apply neg_of_mul_pos_right _ (mul_neg_of_pos_of_neg hC (sub_neg.mpr (hg.trans hac))).le
    exact pos_of_mul_neg_left (neg_of_mul_neg_left he (sub_pos.mpr g.mark.2).le) (sub_neg.mpr hg).le
  have hd {z : ℝ} (hz : z∈Ioo 1 g.h) : 0<p.D z :=
    mul_pos (p.S_pos (zero_lt_one.trans hz.1)) (div_pos_of_neg_of_neg
      (g.above _ ⟨hm.trans hz.1,hz.2.le⟩) (p.A_middle ⟨hz.1,hz.2.trans hl⟩))
  have hi {z : ℝ} (hz : z<g.h) (hz' : 0<z) (he : 0<p.D z) :=
    h.sign_low hp hq hC hm hc.2 hz' (hz.trans (hg.trans hac)) (hz.trans hv) (hz.trans hg) he
  have hf {z : ℝ} (hz : z∈Ioo 1 g.h) : p.slope z<0 :=
    neg_of_mul_pos_left (hi hz.2 (zero_lt_one.trans hz.1) (hd hz)) (p.A_middle ⟨hz.1,hz.2.trans hl⟩).le
  obtain ⟨e,i,he,hi'⟩ := hh.tracks hp
  have ht := i.dominates e hp (by norm_num) (by rw [hi',g.uh]) (by rw [hi',g.dh])
    (fun z hz => (hf hz).trans (by norm_num)) (fun z hz u hv _ he =>
      (hf hz).trans (pos_of_mul_pos_left (hi ((hv.2.trans hz.1).trans hz.2) (g.lp.trans hv.1) (he ▸ hd hz))
        (p.A_low hp.1 hv.2).le))
  exact sub_pos.mpr (by simpa only [he,hi',one_mul] using ht)
end ChamberInputs.Flank