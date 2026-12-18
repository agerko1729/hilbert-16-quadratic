import AscendRailTop261

/-! The opposite wall has increasing slope whenever
approached by three upper attracting returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (LargerSide fit)
variable {p : Params} (hp : LargerSide p) (u : Flight p.flipped)

include hp in
theorem front_absence
    (h : ∃ᶠ v in 𝓝 (Ascend.base p), LargerSide (fit p v) ∧ ¬Nonempty (Fence (fit p v))) :
    u.firstValue≤slope u.b := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := u.west_sign hn
  rw [(dual_rail hp _).1] at h₁
  rw [(dual_rail hp _).2] at h₂
  have ht : 0<res p (slope u.b) 0 := (div_pos_iff_of_pos_right (sq_pos_of_pos hp.pos)).mp h₁
  have hs : 0<railB p (slope u.b) := by
    by_contra! hn
    exact h₂.not_ge (div_nonneg (neg_nonneg.mpr hn) hp.pos.le)
  let m := slope u.b
  have hc : Continuous (fun v : Ascend.Base => res (fit p v) m 0) := by
    simp only [res,dip,off,g,fit,Params.k];fun_prop
  have hd : Continuous (fun v : Ascend.Base => railB (fit p v) m) := by
    simp only [railB,off,fit];fun_prop
  have h₃ : ∀ᶠ v in 𝓝 (Ascend.base p),0<res (fit p v) m 0 :=
    hc.continuousAt.eventually_mem (Ioi_mem_nhds ht)
  have h₄ : ∀ᶠ v in 𝓝 (Ascend.base p),0<railB (fit p v) m :=
    hd.continuousAt.eventually_mem (Ioi_mem_nhds hs)
  obtain ⟨v,⟨h₀,hv⟩,hi,hl⟩ := (h.and_eventually (h₃.and h₄)).exists
  exact hv (flat_fence h₀ u rfl rfl hi hl.le)

include hp in
theorem front_cut (hh : u.firstValue≤slope u.b) : res p (slope u.b) 0≤0 := by
  have ht := mul_nonpos_of_nonneg_of_nonpos (first_weight u).le (sub_nonpos.mpr hh)
  rw [←first_sign u,(dual_rail hp _).1] at ht
  by_contra! hn
  exact ht.not_gt (div_pos hn (sq_pos_of_pos hp.pos))

end Chambers.Bautin.Sky

namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
variable {p : Params} {E x : ℝ}

theorem back_first (h : WideLast p E) (hp : LargerSide p) (u : Flight h.chart.flipped) :
    u.firstValue≤Bautin.Sky.slope u.b := by
  apply Bautin.Sky.front_absence h.range u
  intro hn
  obtain ⟨n,hn⟩ := (h.fields.eventually hn).exists
  have hw := h.mirror n hp
  exact hn ⟨hw,(h.nests n).no_front_fence hw (h.beta n)⟩

theorem calibrated_back (h : WideLast p E) (hp : LargerSide p) (u : Flight h.chart.flipped)
    (ht : 0<h.chart.field.trace h.src) (hr : Cross h.chart h.src x)
    (hn : 0≤deriv (FourCycles.Confinement.delta h.chart.field h.src) x) :
    ChamberMixed.Box h.chart := by
  obtain ⟨b,hb⟩ := Bautin.Sky.at_wall h.range h.box u (Bautin.Sky.front_cut h.range u (h.back_first hp u))
  have hA : 0<h.chart.A := h.range.pos
  have hW : FourCycles.Positive.Represents h.chart h.B := h.box.toRepresents
  have hv := mul_neg_of_pos_of_neg (add_pos zero_lt_one hA) (h.alpha ht hr)
  rw [hW.shift_eq] at hv
  have hj := pos_of_mul_neg_right (neg_of_mul_neg_left hv (add_pos hA h.B.S_pos).le)
    (neg_neg_of_pos h.B.u_pos).le
  obtain ⟨G,P,r,hg,_,he,hs⟩ := middle hr hn
  exact ChamberMixed.from_wall h.range.hp hW hj h.range.contrast.le hg he hs hb

end Chambers.Ascend.WideLast