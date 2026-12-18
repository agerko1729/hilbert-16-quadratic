import AscendDuetMark261

/-! At a weak mark with nonnegative first focal quantity, choose
    a constant initial angle giving strictly inward force.
    This strict linear coefficient persists on the closed height band. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {b : FourCycles.Positive.Profile} {m : Plane}

theorem Horizon.vertex (h : Horizon p m) : m=Ascend.vertex p :=
  (wide_vertex h.toLargerSide h.zero h.well.upper h.weak).1

theorem Horizon.focus (h : Horizon p m) : Focused p := by
  obtain ⟨ha,hn⟩ := wide_vertex h.toLargerSide h.zero h.well.upper h.weak
  exact ⟨⟨h.toLargerSide.hp,h.left,sub_pos.mpr h.right,hn,h.theta,h.beta⟩,ha ▸ h.well.positive⟩

theorem Horizon.score (h : Horizon p m) : 0≤Ascend.score p := by
  have he := h.focus.first
  rw [←h.vertex] at he
  exact nonneg_of_mul_nonneg_right (he ▸ mul_nonneg (pow_nonneg h.focus.pos.le _) h.first) h.pos

theorem root_radius (w : Focused p) (h : FourCycles.Positive.Represents p b) : b.ρ=p.A := by
  have he := h.shift_eq
  have ha := w.toRegularEnd
  have h₁ : p.α=0 := ha.pole
  rw [h₁,mul_zero] at he
  have hd := ((mul_eq_zero.mp he.symm).resolve_right (add_pos (h.A ▸ b.A_pos) b.S_pos).ne')
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr b.u_pos.ne'))).trans h.A

theorem score_formula (w : Focused p) (h : FourCycles.Positive.Represents p b) :
    score p=b.u*((p.q*p.A-p.k)*b.S-p.A*(1+p.k+p.k*p.A)) := by
  have hb : p.β=b.u*(b.S-1) := by
    unfold Params.β
    rw [(Fence.Two.levels h).2,root_radius w h]
    have := h.A ▸ b.A_pos
    unfold FourCycles.Positive.Profile.s
    field_simp;ring
  rw [score,hb,h.u_eq]
  unfold Params.k;ring

theorem initial (w : Band p) (f : Focused p) (h : FourCycles.Positive.Represents p b)
    (hs : 0≤score p) :
    p.k<p.q*p.A ∧ ∃z∈Ioc (0:ℝ) 1,railB p (angle p z)<0 ∧ (z=1 ∨ res p (angle p z) 0<0) := by
  have ha := w.pos
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have hr := root_radius f h
  rw [score_formula f h] at hs
  have hi := sub_nonneg.mp (nonneg_of_mul_nonneg_right hs b.u_pos)
  have he : p.A<(p.q*p.A-p.k)*b.S := by
    linarith only [hi,mul_pos ha hk,mul_pos ha (mul_pos hk ha)]
  have hA := sub_pos.mp (pos_of_mul_pos_left (ha.trans he) b.S_pos.le)
  obtain ⟨hb,_,hj,hj',hu⟩ := bounds w.toLargerSide
  have hB : 0<B p := by linarith
  have hJ := zero_lt_one.trans hj
  let a := B p*b.S/J p
  have hp : 0<a := div_pos (mul_pos hB b.S_pos) hJ
  have hle : a≤1 := by
    apply (div_le_one hJ).mpr
    have he := w.cap h
    rw [hr] at he
    exact le_of_mul_le_mul_left (by linarith only [he]) ha
  have hh : 2-J p<p.k := by
    have he : 2-J p=p.k/(1+p.q) := by unfold J Params.k;field_simp;ring
    rw [he];exact div_lt_self hk (by linarith)
  have hi : 2*(p.q*p.A-p.k)<2*p.A-(2-J p) := by
    unfold Params.k at *
    linarith only [hh,hk,mul_pos hk ha]
  have hg : (2*(1-p.A)-J p)*b.S+J p*p.A<0 := by
    linarith only [he,mul_lt_mul_of_pos_right hi b.S_pos,mul_lt_mul_of_pos_right hj' ha]
  have hl : railB p (angle p a)<0 := by
    rw [(horizontal w.toLargerSide h a).2,hr]
    apply mul_neg_of_pos_of_neg hu
    apply neg_of_mul_neg_left _ hJ.le
    unfold a
    field_simp
    linarith only [mul_neg_of_pos_of_neg hB hg]
  refine ⟨hA,?_⟩
  rcases hle.eq_or_lt with e|e
  · exact ⟨a,⟨hp,hle⟩,hl,.inl e⟩
  have hc : Continuous (fun x => railB p (angle p x)) := by unfold railB angle;fun_prop
  obtain ⟨z,hz,hn⟩ := ((show ∀ᶠ z in 𝓝[>] a,z∈Ioo a 1 from Ioo_mem_nhdsGT e).and
    ((hc.continuousAt.eventually_mem (Iio_mem_nhds hl)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z,⟨hp.trans hz.1,hz.2.le⟩,hn,.inr ?_⟩
  rw [(horizontal w.toLargerSide h z).1,hr]
  apply mul_neg_of_pos_of_neg hu
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hJ).mp hz.1) ha]

end Chambers.Ascend.Duets
