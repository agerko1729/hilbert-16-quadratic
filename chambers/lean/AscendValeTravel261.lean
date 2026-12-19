import AscendValeStrip261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

variable {q : Params}
def goal (p : Params) : Plane := (max p.q (33/100),max p.C (-(1/100)))
def box (p : Params) := Icc p.q (goal p).1 ×ˢ Icc p.C (goal p).2
def rise (v : Plane) := v.1+v.2
theorem here (p : Params) : angle p∈box p :=
  ⟨⟨le_rfl,le_max_left _ _⟩,⟨le_rfl,le_max_left _ _⟩⟩
theorem destination (p : Params) : goal p∈box p :=
  ⟨⟨le_max_left _ _,le_rfl⟩,⟨le_max_left _ _,le_rfl⟩⟩
theorem ceiling_q (h : Index p) : (goal p).1<1/3 := max_lt h.high (by norm_num)

theorem theta_eq (p : Params) (h : 0<p.q) (hk : p.q<1) :
    p.θ=p.C+(1-p.t^2)/(4*p.k) := by
  have hp := sub_pos.mpr hk
  unfold Params.θ Params.t Params.k
  field_simp;ring

theorem theta_rise (hp : 0<p.q) (hq : p.q≤q.q) (hk : q.q<1) (hc : p.C≤q.C) : p.θ≤q.θ := by
  have hv := hp.trans_le hq
  rw [theta_eq p hp (hq.trans_lt hk),theta_eq q hv hk]
  have hq' : q.t≤p.t := by
    unfold Params.t;gcongr
  have hp' : p.t≤1 := by
    rw [Params.t,←one_div,div_le_one (by positivity)];linarith
  have hu : 0<q.t := by unfold Params.t;positivity
  have hv : 0≤1-p.t^2 := sub_nonneg.mpr (by nlinarith only [hp',hu,hq',sq_nonneg (p.t-1)])
  have he := sub_pos.mpr hk
  unfold Params.k
  gcongr
  exact hv.trans (sub_le_sub_left (pow_le_pow_left₀ hu.le hq' 2) _)

theorem box_index (h : Index p) (hq : 0<p.q) (hh : angle q∈box p) : Index q := by
  have hi := hh.1.2.trans_lt (ceiling_q h)
  have ht := hq.trans_le hh.1.1
  have he : q.C≠0 := by
    rcases h.force.lt_or_gt with hc|hc
    · exact (hh.2.2.trans_lt (max_lt hc (by norm_num))).ne
    exact (hc.trans_le hh.2.1).ne'
  refine ⟨h.low.trans_le hh.1.1,hi,ht.ne',he,?_⟩
  exact h.theta.trans_le (theta_rise hq hh.1.1 (hi.trans (by norm_num)) hh.2.1)

theorem Board.box (h : Index p) (hq : 0<p.q) {L : ℝ} (hl : 0<L) : Board (box p) L := by
  refine ⟨isCompact_Icc.prod isCompact_Icc,hl,?_⟩
  intro v hv
  exact ⟨box_index h hq hv,fun he => (he.not_ge (hq.trans_le hv.1.1).le).elim⟩

def way (x y : Plane) (s : ℝ) := x+s • (y-x)
@[simp] theorem way_from (x y : Plane) : way x y 0=x := by simp [way]
theorem way_in {x : Plane} (hx : x∈box p) (hs : s∈Icc (0:ℝ) 1) : way x (goal p) s∈box p := by
  have he : way x (goal p) s=(1-s) • x+s • goal p := by unfold way;module
  rw [he]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)) hx (destination p) (sub_nonneg.mpr hs.2) hs.1 (by ring)

theorem way_up {x : Plane} (hx : x∈box p) (he : x≠goal p) (hs : 0<s) :
    rise x<rise (way x (goal p) s) := by
  have ha : rise x<rise (goal p) := by
    rcases hx.1.2.eq_or_lt with hh|hh
    · exact add_lt_add_of_le_of_lt hh.le (hx.2.2.lt_of_ne fun h => he (Prod.ext hh h))
    exact add_lt_add_of_lt_of_le hh hx.2.2
  have ht := mul_pos hs (sub_pos.mpr ha)
  unfold rise way at *;dsimp;linarith only [ht]

end Chambers.Ascend.Basin.Vale
