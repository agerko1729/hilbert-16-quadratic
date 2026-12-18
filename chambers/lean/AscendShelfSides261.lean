import AscendPressNorth261
import AscendPressFence261
import AscendPressRoof261

/-! Each mixed wall on the accessible trace sheet
has a neighborhood disjoint from the other wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin.Sky (Flight railB res slope)
open Bautin.Sky.Press (north north_eq)
variable {p : Params} {x : U} {v : Site}

def tall (p : Params) := res p (north p) 0
def side (p : Params) := railB p (north p)

theorem side_reg (h : LargerSide (form v)) : ContinuousAt (fun v => tall (form v)) v ∧
    ContinuousAt (fun v => side (form v)) v := by
  have hq : 0<v.1.1 := h.left
  have hk : 0<1-v.1.1 := sub_pos.mpr h.right
  simp only [side,tall,north,railB,res,Bautin.Sky.off,Bautin.Sky.g,Bautin.Sky.dip,form,Params.k]
  constructor <;> fun_prop (disch:=positivity)

namespace Approach
variable (h : Approach x v)
include h

theorem front (u : Flight h.chart) : 0<tall h.chart ∧ side h.chart<0 := by
  obtain ⟨_,hb⟩ := h.box
  have hh := Bautin.Sky.res_low h.range hb
  rw [Bautin.Sky.first_sign u] at hh
  have hl := sub_pos.mp (pos_of_mul_pos_right hh (Bautin.Sky.first_weight u).le)
  have hn : slope u.b<u.firstValue := by
    by_contra! hn
    exact u.not_weak hn h.range hl h.focused.zero
  unfold tall side
  rw [north_eq u]
  exact u.west_sign hn

theorem back (u : Flight h.chart.flipped) :
    (tall h.chart<0 ∧ sunken h.chart≤h.chart.e) ∨ 0<side h.chart := by
  obtain ⟨_,hb⟩ := h.box
  have hh := Bautin.Sky.Press.constant_back h.range h.focused hb u
  have he : north h.chart=slope u.b := north_eq u
  rcases lt_or_gt_of_ne hh with hl|hl
  · have ht := mul_neg_of_pos_of_neg (Bautin.Sky.first_weight u) (sub_neg.mpr hl)
    rw [←Bautin.Sky.first_sign u,(Bautin.Sky.dual_rail h.range _).1] at ht
    have hz : res h.chart (slope u.b) 0<0 := by
      by_contra! hn
      exact ht.not_ge (div_nonneg hn (sq_nonneg _))
    obtain ⟨b,hW⟩ := Bautin.Sky.at_wall h.range hb u hz.le
    exact .inl ⟨by rwa [tall,he],hb.wall_margin h.range hW⟩
  have hs := (u.west_sign hl).2
  rw [(Bautin.Sky.dual_rail h.range _).2] at hs
  right
  rw [side,he]
  by_contra! hn
  exact hs.not_ge (div_nonneg (neg_nonneg.mpr hn) h.range.pos.le)

theorem opposite_near (u : Flight h.chart) :
    ∀ᶠ w in 𝓝 v, ∀ k : Approach x w, ¬Nonempty (Flight k.chart.flipped) := by
  obtain ⟨h₁,h₂⟩ := h.front u
  obtain ⟨hc,hd⟩ := side_reg h.range
  filter_upwards [hc.eventually_mem (Ioi_mem_nhds h₁),hd.eventually_mem (Iio_mem_nhds h₂)] with w hw ht k
  rintro ⟨a⟩
  rcases k.back a with h|h
  · exact hw.not_ge h.1.le
  exact ht.not_ge h.le

theorem forward_near (u : Flight h.chart.flipped) :
    ∀ᶠ w in 𝓝 v, ∀ k : Approach x w, ¬Nonempty (Flight k.chart) := by
  obtain ⟨hc,hd⟩ := side_reg h.range
  rcases h.back u with hh|hh
  · filter_upwards [hc.eventually_mem (Iio_mem_nhds hh.1)] with w hw k
    rintro ⟨a⟩
    exact hw.not_ge (k.front a).1.le
  filter_upwards [hd.eventually_mem (Ioi_mem_nhds hh)] with w hw k
  rintro ⟨a⟩
  exact hw.not_ge (k.front a).2.le

theorem shadow (u : Flight h.chart) (hn : Hopf.first (Bautin.model h.chart) h.src<0) : Pulse v := by
  obtain ⟨_,hb⟩ := h.box
  obtain ⟨r,hr,_⟩ := h.strength.2.2.resolve_left hn.ne
  have hw := hb.upper_well h.range h.strength.2.1 h.focused.zero le_rfl
  exact hw.weak_dip (h.range.finite_fixed h.pure) h.focused.weak hn hr u

end Approach
end Chambers.Ascend.Shelf