import SctFar261
import PositiveStrict261

/-! In the three-direction saddle chart, a nonnegative-trace
    upper mark with no companion of like sign has strict
    contraction on every surrounding orbit. -/
open Set
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams Loop)
open ChamberInputs.Other (point trace zero)
variable {p : DoubleParams} {c : RChart} {m : Plane}

theorem residues (hp : p.regular) (he : p.field.eval m=0) (hy : 0<m.2)
    (ht : 0≤p.field.trace m) (hs : alone p.field m) (g : p.Graph m.2) :
    0≤p.U ∧ 0≤p.V := by
  have ha : p.A m.2≤0 := by
    rw [trace hp he hy,le_div_iff₀ hy,zero_mul,neg_nonneg] at ht
    exact ht
  have h₁ : 1≤m.2 := le_of_not_gt fun h => ha.not_gt (p.A_low hp.1 h)
  have h₂ : m.2≤p.K := le_of_not_gt fun h => ha.not_gt (p.A_high hp.1 h)
  have hroot (y : ℝ) (hy : y∈Icc 1 p.K) (hv : p.R y=0) : y=m.2 := by
    have hv' := zero (zero_lt_one.trans_le hy.1) hv
    have hpos : 0<(point p y).2 := zero_lt_one.trans_le hy.1
    have hh : 0≤p.field.trace (point p y) := by
      rw [trace hp hv' hpos]
      exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2))) hpos.le
    exact congrArg Prod.snd (hs _ hv' hpos hh)
  have hc : ContinuousOn p.R (Icc 1 p.K) := by
    intro y hy
    have hn := (zero_lt_one.trans_le hy.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold DoubleParams.R FourCycles.Perko.Chart.R FourCycles.Poly.eval
    fun_prop
  have hlow : 0≤p.R 1 := by
    rcases h₁.eq_or_lt with e|h
    · rw [e,g.R_mark]
    by_contra! hneg
    let a := max 1 g.l
    have hu : a<m.2 := max_lt h g.mark.1
    have ha : 0<p.R a := g.below _ ⟨le_max_right _ _,hu⟩
    have hsub : Icc 1 a⊆Icc 1 p.K := Icc_subset_Icc_right (hu.le.trans h₂)
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc (le_max_left _ _) (hc.mono hsub) ⟨hneg.le,ha.le⟩
    exact (hy.2.trans_lt hu).ne (hroot y (hsub hy) he)
  have hhigh : p.R p.K≤0 := by
    rcases h₂.eq_or_lt with e|h
    · rw [←e,g.R_mark]
    by_contra! hpos
    let a := min p.K g.h
    have hu : m.2<a := lt_min h g.mark.2
    have ha : p.R a<0 := g.above _ ⟨hu,min_le_right _ _⟩
    have hsub : Icc a p.K⊆Icc 1 p.K := Icc_subset_Icc_left (h₁.trans hu.le)
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc (min_le_left _ _) (hc.mono hsub) ⟨ha.le,hpos.le⟩
    exact (hu.trans_le hy.1).ne' (hroot y (hsub hy) he)
  exact ⟨div_nonneg hlow (sub_nonneg.mpr hp.1.le),div_nonneg (neg_nonneg.mpr hhigh) (sub_nonneg.mpr hp.1.le)⟩

theorem middle_strict (hp : p.regular) (hq : 0<p.q) (hk : p.q<1) (hl : 0<p.L)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : 0≤p.field.trace m) (hs : alone p.field m) :
    Fence.Strict p.field m := by
  intro G hG P x hP
  obtain ⟨t,ht',z,hz,hper,e,hno,hder⟩ := hP.multiplier
  let L : Loop p.field := ⟨z,hz,⟨t/2,0,hno _ ⟨by linarith,by linarith⟩⟩,t,ht',hper⟩
  obtain ⟨s,g,_,hg⟩ := p.graph_of_upper hp L hy (e.symm ▸ hG) he
  obtain ⟨hu,hv⟩ := residues hp he hy ht hs g
  have h' := DoubleParams.span_integral_eq s hno
  rw [hder,←Real.exp_zero,Real.exp_lt_exp]
  exact (hg.trans h').symm.trans_lt (g.residues_attract hp hq hk hl hu hv)

theorem Range.strict (h : Range c) (he : c.field.eval m=0) (hy : 0<m.2)
    (ht : 0≤c.field.trace m) (hs : alone c.field m) : Fence.Strict c.field m := by
  by_cases ho : c.HasOrbit m
  swap; exact fun _ hi _ _ hr => (ho ⟨_,hr.1,hi⟩).elim
  have hb := h.negative he hy ht hs ho
  obtain ⟨G,hG,hi⟩ := ho
  obtain ⟨w⟩ := h.neg_roots hb hy hG hi
  have hpos : 0< -c.B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  apply Fence.Strict.pull w.change (inv_pos.mpr hpos) hc
  apply middle_strict (h.reg w) h.pos h.small (h.score w) (w.change.equilibrium he)
  · rw [w.ordinate];exact div_pos hy w.hr
  · rw [w.trace];exact div_nonneg ht hpos.le
  intro n he hn ht
  obtain ⟨v,rfl⟩ := w.change.map.surjective n
  have hv := w.change.symm.equilibrium he
  change c.field.eval (w.change.map.symm (w.change.map v))=0 at hv
  rw [Homeomorph.symm_apply_apply] at hv
  rw [w.ordinate,div_pos_iff_of_pos_right w.hr] at hn
  rw [w.trace,le_div_iff₀ hpos,zero_mul] at ht
  rw [hs v hv hn ht]

theorem Range.narrow (h : Range c) (he : c.field.eval m=0) (hy : 0<m.2)
    (ht : 0≤c.field.trace m) (hs : alone c.field m) : Tests.Narrow c.field m :=
  (h.strict he hy ht hs).subsingle hy

end Chambers.Sct
