import AscendDuetInitial261
import AscendDuetTrap261

/-! A strong source with a noncontracting return never
    has positive exterior displacement on the dual height band.
    This eliminates the entire isolated-pair case. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {c R f : ℝ}

theorem angled (w : LargerSide p) (hf : f∈Ioc (0:ℝ) 1) :
    2*p.k*angle p f<1 ∧ 0<gain p (angle p f) ∧ railA p (angle p f)≤0 := by
  have hq := w.left
  have hk := left_k w
  obtain ⟨ht,hu⟩ := width w
  have ha : τ p*f<1/2 := lt_of_le_of_lt (mul_le_of_le_one_right ht.le hf.2) hu
  have hv := mul_pos ht hf.1
  refine ⟨?_,?_,?_⟩
  · unfold angle
    field_simp
    linarith only [ha]
  · unfold gain angle
    field_simp
    linarith only [hv]
  rw [angular w]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (bounds w).2.2.2.2.le
    (sub_nonpos.mpr hf.2)) (sub_nonneg.mpr (ha.le.trans (bounds w).1.le))

theorem board_vertex (w : LargerSide p) (hf : f∈Ioc (0:ℝ) 1) (hi : p.k<p.q*p.A) :
    0<board p (angle p f) (vertex p) := by
  have hq := w.left
  have hp := w.pos
  have hk := left_k w
  have he : 1/(1+2*p.q)<angle p f*p.A := by
    unfold angle
    field_simp
    linarith only [hi,mul_pos (mul_pos (width w).1 hf.1) hp]
  have hd : dip p<g p := div_lt_self w.g_pos (by linarith only [hq])
  have hh : g p<angle p f*p.A^2 := by
    unfold g
    rw [div_eq_mul_inv,←one_div]
    linarith only [mul_lt_mul_of_pos_right he hp]
  have hz : off p+p.t=g p := by unfold off Params.t g;ring
  unfold board vertex
  simp only [sub_neg_eq_add,hz]
  linarith only [hh,hd,mul_pos w.g_pos hp]

theorem inward_near (h : Band p) (hf : f∈Ioc (0:ℝ) 1) (hi : p.k<p.q*p.A)
    (he : railB p (angle p f)<0) (hj : f=1 ∨ res p (angle p f) 0<0) :
    ∀ᶠ z in 𝓝 (base p,vertex p),Band (fit p z.1) →
      inward (fit p z.1) (angle p f) ∧ 0<board (fit p z.1) (angle p f) z.2 := by
  let s := angle p f
  have he' : Continuous (fun v : Base × Plane => railB (fit p v.1) s) := by
    simp only [railB,off,fit];fun_prop
  have hd : Continuous (fun v : Base × Plane => board (fit p v.1) s v.2) := by
    simp only [board,off,dip,g,fit];fun_prop
  have hc : ∀ᶠ z in 𝓝 (base p,vertex p), Band (fit p z.1) → res (fit p z.1) s 0≤0 := by
    rcases hj with rfl|hj
    · unfold s;rw [eq_one h.toLargerSide]
      exact Eventually.of_forall (fun _ hk => hk.high)
    have ht : Continuous (fun v : Base × Plane => res (fit p v.1) s 0) := by
      simp only [res,dip,off,g,fit,Params.k];fun_prop
    filter_upwards [ht.continuousAt.eventually_mem (Iio_mem_nhds hj)] with z hz _
    exact hz.le
  filter_upwards [hc,he'.continuousAt.eventually_mem (Iio_mem_nhds he),
    hd.continuousAt.eventually_mem (Ioi_mem_nhds (board_vertex h.toLargerSide hf hi))] with z hz he hd w
  refine ⟨fun y hy => ?_,hd⟩
  rw [res_expand]
  exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (angled w.toLargerSide hf).2.2 (sq_nonneg _)) (mul_neg_of_neg_of_pos he hy)) (hz w)

theorem Horizon.impossible (h : Horizon p m) : False := by
  obtain ⟨b,hb⟩ := h.box
  obtain ⟨hi,f,hf,he,hj⟩ := initial h.toBand h.focus hb.toRepresents h.score
  obtain ⟨v,a,c,T,hv,ha,hs⟩ := h.near
  have hw := inward_near h.toBand hf hi he hj
  rw [←h.vertex] at hw
  obtain ⟨n,hn⟩ := ((hv.prodMk_nhds ha).eventually hw).exists
  let t := hs n
  obtain ⟨h₁,h₂⟩ := hn t.toBand
  obtain ⟨b,hb⟩ := t.box
  have hu := t.short hb
  have hk := hb.upper_well t.toLargerSide hu t.cross.zero t.above.le
  obtain ⟨R,hr,hS,hF,hD⟩ := trapped_source hk t.trace (hb.pure t.toLargerSide hu)
    (s:=angle p f) (angled h.toLargerSide hf).1 h₁ h₂
  exact hD.not_gt (t.after hF (hS.part t.cross.ray.pos))

theorem no_bare : ¬Bare p m c R := by
  intro h
  obtain ⟨p,a,ha⟩ := maximize h
  exact ha.impossible

end Chambers.Ascend.Duets
