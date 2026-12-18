import AscendRoofWall261

/-! A fixed lower cutoff in the horizontal coefficient
lies strictly below any limiting opposite connection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ}

def sunken (p : Params) := 4*p.θ-|weight p|

theorem FullBox.wall_margin {a : FourCycles.Positive.Profile} {b : ℝ}
    (h : FullBox p a) (w : LargerSide p) (hW : ChamberMixed.Wall a b) :
    sunken p≤p.e := by
  obtain ⟨hb,_,hW⟩ := hW
  have hm : a.S-a.ρ≤4 := by
    rcases hW with hh|hh
    · rw [h.A,h.q] at hh
      have hv : (1+3*p.q)/(1+p.q)≤2 := (div_le_iff₀ (by linarith [w.left])).mpr (by linarith [w.right])
      have hi := hh.trans (mul_le_mul_of_nonneg_right hv w.pos.le)
      have hl := mul_le_mul_of_nonneg_right hb (mul_nonneg a.ρ_pos.le a.S_pos.le)
      have hr := mul_le_mul_of_nonneg_right h.left a.S_pos.le
      have hu : p.A*a.S≤p.A*4 := by linarith only [hi,hl,hr]
      linarith only [(mul_le_mul_iff_right₀ w.pos).mp hu,a.ρ_pos]
    by_contra! hn
    have hi := mul_lt_mul_of_pos_left hn (show 0<b by linarith)
    linarith only [hi,hh,hb,a.A_pos]
  have he := congrArg (fun v : Base => v.2.1) (lift_eq w.hp h.toRepresents)
  change weight p*(1-p.A)-p.θ*(a.ρ-a.S)=p.e at he
  have ha : |1-p.A|≤1 := abs_le.mpr ⟨by linarith [h.radius],by linarith [w.pos]⟩
  have hv := mul_le_mul_of_nonneg_left ha (abs_nonneg (weight p))
  rw [←abs_mul,mul_one] at hv
  unfold sunken
  linarith only [he,hv,neg_abs_le (weight p*(1-p.A)),mul_le_mul_of_nonpos_left hm w.theta.le]

theorem WideLast.back_margin (h : WideLast p E) (hp : LargerSide p) (u : Flight h.chart.flipped)
    (he : E<sunken p) : E<h.u.2.1 := by
  obtain ⟨b,hb⟩ := Bautin.Sky.at_wall h.range h.box u (Bautin.Sky.front_cut h.range u (h.back_first hp u))
  exact he.trans_le (h.box.wall_margin h.range hb)

def WideLast.Single (h : WideLast p E) := ∀ n, (fit p (h.v n)).field.cycles.encard=3

theorem WideLast.single (h : WideLast p E) (hc : p.field.cycles.encard=3) : h.Single := by
  intro n
  have hj := (h.members n).2.2.1
  have hg := Bautin.same_count (mk_eq_of_joined hj.joined_subtype)
  change (field (Bautin.model p)).cycles.encard=(field (Bautin.model (fit p (h.v n)))).cycles.encard at hg
  rw [model_field,model_field,hc] at hg
  exact hg.symm

end Chambers.Ascend