import AscendLeast261
import AscendMatch261
import AscendNegative261

/-! Negative degree in the least-index sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open FourCycles (Params)
variable {p : Raw} {m : Plane}

theorem least_c (h : (p.make,m)∈fired) (hq : -(1/2)<p.q) (hk : p.q<0)
    (hs : 0≤(Tests.chart p).score) :
    ∃ c, 0<(Tests.chart (varyC p m c)).score ∧
      ((varyC p m c).make,m)∈fired ∧ JoinedIn U p.make (varyC p m c).make := by
  obtain ⟨c,hc,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    ((varies h).filter_mono (show 𝓝[>] p.C≤𝓝 p.C from nhdsWithin_le_nhds))).exists
  refine ⟨c,?_,h₁,h₂⟩
  apply lt_of_le_of_lt hs
  change (1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2<(1-p.q)*(1+2*p.q)^2*c+p.q*(1+p.q)*p.B^2
  have hh : 0<1+2*p.q := by linarith
  have hv : 0<1-p.q := by linarith
  exact add_lt_add_left (mul_lt_mul_of_pos_left hc (by positivity)) _

theorem least_strict {c : FourCycles.Perko.Chart} (w : c.Roots) (hq : -(1/2)<c.q)
    (hk : c.q<0) (he : 0<c.score) : 0<w.params.θ := by
  have hb := w.B_ne
  have hh : 0<1+2*c.q := by linarith
  have hv : 0<1-c.q := by linarith
  have hpos : 0<c.B^2*((1-c.q)*(1+2*c.q)^2) := by positivity
  have hid : w.params.θ*(c.B^2*((1-c.q)*(1+2*c.q)^2))=c.score := by
    dsimp only [FourCycles.Params.θ,FourCycles.Params.k,FourCycles.Perko.Chart.Roots.params,FourCycles.Perko.Chart.score]
    have hn : 1+c.q*2≠0 := by linarith
    field_simp
  exact pos_of_mul_pos_left (he.trans_eq hid.symm) hpos.le

structure LeastSide (p : Params) : Prop where
  pos : 0<p.A
  left : -(1/2)<p.q
  right : p.q<0
  theta : 0<p.θ

theorem LeastSide.hp {p : Params} (h : LeastSide p) : p.saddleRange :=
  ⟨h.pos,by unfold Params.k;linarith [h.right],h.right.ne,by linarith [h.left]⟩

theorem Stack.least_sink {p : Params} (t : Stack p m) (h : LeastSide p) :
    p.field.trace m<0 ∧ 0<p.α := by
  have hm : m∈p.field.marks := by
    change (p.field.nest m).Nonempty
    by_contra! he
    have hv := t.count
    rw [he] at hv
    norm_num at hv
  rcases Params.sign_of_upper_mark h.hp t.low.pos hm with hf|⟨hs,_⟩|⟨ht,_⟩
  · exact hf
  · exact (t.strong hs).elim
  have hu : p.A<m.2 := by
    rw [Params.mark_trace h.hp t.low.pos t.low.zero,Params.h,div_pos_iff_of_pos_right t.low.pos] at ht
    exact sub_pos.mp (pos_of_mul_pos_left ht (by linarith [t.low.pos]))
  have hc := t.count.trans (ChamberNegative.source_two h.pos h.left h.right h.theta t.low.zero hu)
  norm_num at hc

end Chambers.Ascend
