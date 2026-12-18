import AscendDuetBare261
import AscendDuetWide261

/-! A uniform cutoff on the linear coefficient is automatic
    for a bare pair. Therefore no artificial lower barrier in
    the e-coordinate is needed when maximizing A. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {c R : ℝ} {b : FourCycles.Positive.Profile}

theorem Band.cap (h : Band p) (hp : FourCycles.Positive.Represents p b) :
    B p*b.ρ*b.S≤p.A*J p := by
  have ht := h.high
  rw [←eq_one h.toLargerSide,(horizontal h.toLargerSide hp 1).1,mul_one] at ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht (bounds h.toLargerSide).2.2.2.2)

theorem Band.maxS (h : Band p) (hp : FullBox p b) : b.S<4 := by
  have hc := h.cap hp.toRepresents
  obtain ⟨hb,_,_,hj,_⟩ := bounds h.toLargerSide
  have hk : 0<B p := by linarith only [hb]
  have hu : B p*b.S<2 := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    linarith only [hc,mul_le_mul_of_nonneg_right hp.left (mul_pos hk b.S_pos).le,mul_lt_mul_of_pos_left hj h.pos]
  linarith only [hu,mul_lt_mul_of_pos_right hb b.S_pos]

def edge (p : Params) := -|weight p|+4*p.θ

theorem Band.edge_le (h : Band p) (hp : FullBox p b) : edge p≤p.e := by
  have he := congrArg (fun v : Base => v.2.1) (lift_eq h.toLargerSide.hp hp.toRepresents)
  change weight p*(1-p.A)-p.θ*(b.ρ-b.S)=p.e at he
  have hv : |1-p.A|≤1 := abs_le.mpr ⟨by linarith [hp.radius],by linarith [h.pos]⟩
  have hu : |weight p*(1-p.A)|≤|weight p| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hv
  unfold edge
  linarith only [he,(abs_le.mp hu).1,mul_lt_mul_of_neg_left (h.maxS hp) h.theta,
    mul_neg_of_neg_of_pos h.theta b.ρ_pos]

def choices (p : Params) : Set Base := {v | p.A≤v.1 ∧ ∃m c R,Bare (fit p v) m c R}
theorem compact_choices : closure (choices p)⊆lift p '' fullBody p (edge p) := by
  apply closure_minimal _ ((compact_fullBody p _).image (lift_cont p)).isClosed
  rintro u ⟨ha,m,c,R,h⟩
  obtain ⟨b,hb⟩ := h.box
  exact hb.inside ha (h.toBand.edge_le hb)

theorem continuous_cap : Continuous (fun u : Base => res (fit p u) (north p) 0) := by
  simp only [res,dip,off,g,fit,Params.k]
  fun_prop

theorem closed_band (h : LargerSide p) {u : Base} (hu : u∈closure (choices p))
    (hb : FullBox (fit p u) b) : Band (fit p u) := by
  have w := larger_fit h hb.basic.1
  have hc := closure_minimal (s:=choices p) (t:={u : Base | res (fit p u) (north p) 0≤0})
    (fun _ hu => hu.2.choose_spec.choose_spec.choose_spec.high) (isClosed_le continuous_cap continuous_const)
  refine ⟨w,?_,hc hu⟩
  obtain ⟨hl,_,_,_,hi⟩ := bounds w
  rw [(horizontal w hb.toRepresents 0).1,mul_zero,sub_zero]
  exact mul_pos hi (mul_pos (mul_pos (by linarith) b.ρ_pos) b.S_pos)

end Chambers.Ascend.Duets
