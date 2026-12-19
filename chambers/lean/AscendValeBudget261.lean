import AscendValeTravel261
import AscendValeBarrier261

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

open ChamberWeakBound (X label)
variable {q : Params} {v : ℝ}
def expense (q : Params) := 1/(4*q.q)+max 0 (goal q).2
def slack (q : Params) := 1/3-(goal q).1
def budget (q : Params) := label q+1+(expense q)^2/(slack q)^3

theorem bound_tag (h : Mark p) (hp : Index q) (hq : 0<q.q) (hg : angle p∈box q) (c : Crash p v) :
    tag p≤(expense q)^2/(slack q)^3 := by
  have hb := h.theta.trans h.toArea.back
  have ha := h.toArea.pos
  have hA : 0<1+p.A := add_pos zero_lt_one ha
  have hu := X_pos h.toArea
  have ht : 0<slack q := sub_pos.mpr (ceiling_q hp)
  have hk : 0<expense q := by unfold expense;positivity
  have hq' : 0<p.q := hq.trans_le hg.1.1
  have he := crash_bound h c
  have h₀ : p.A/(4*p.q)≤p.A/(4*q.q) := by gcongr;exact hg.1.1
  have h₁ : p.β/(1+p.A)≤expense q := by
    rw [div_le_iff₀ hA]
    have hw := mul_nonneg (show 0≤(1+p.q)*p.t^2 by positivity) (show 0≤p.A-1 by linarith only [h.toArea.large])
    have hd := mul_nonneg ha.le (le_max_left 0 (goal q).2)
    have hmax : max 0 p.C≤max 0 (goal q).2 := max_le_max_left 0 hg.2.2
    have hv : 0<1/(4*q.q) := by positivity
    unfold expense
    simp only [div_eq_mul_inv] at h₀ he hv ⊢
    linarith only [hw,hd,hmax,he,h₀,hv]
  have h₂ : slack q≤X p/(1+p.A) := by
    rw [le_div_iff₀ hA];unfold slack X Params.k
    have hm := mul_le_mul_of_nonneg_right hg.1.2 hA.le
    simp only [angle] at hm
    linarith only [hm,h.toArea.large]
  have hh : tag p=(p.β/(1+p.A))^2/(X p/(1+p.A))^3 := by
    unfold tag;rw [exchange h];field_simp
  rw [hh];gcongr

theorem budget_gt (h : Mark p) : label p<budget p := by
  have ht : 0<slack p := sub_pos.mpr (ceiling_q h.toArea.toIndex)
  have hp : 0≤(expense p)^2/(slack p)^3 := by positivity
  unfold budget;linarith

theorem budget_wall (h : Mark p) (hh : Mark q) (hq : 0<q.q) (hg : angle p∈box q)
    (hs : ¬SimpleZeros (model p)) : tag p<(budget q)^2 := by
  obtain ⟨v,c⟩ := h.toArea.crash h.zero h.range.1 h.positive hs
  have hv := bound_tag h hh.toArea.toIndex hq hg c
  have he : tag p<budget q-1 := by unfold budget;linarith only [hv,label_pos hh]
  nlinarith only [he,sq_nonneg (budget q-1/2)]

end Chambers.Ascend.Basin.Vale
