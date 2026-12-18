import AscendBasinCrack261

/-! At a collision the passive variation is strictly
smaller than the active pressure on a neutral orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.Confinement (c₁ c₂)
open FourCycles.Variation (κ b₀)
open Motion (col Q)
variable {p : Params} {v w x : ℝ}

def speed (p : Params) (v : ℝ) (w : Base) :=
  -w.2.1*v^3+(w.2.2-w.1*p.t)*v^2-(2*p.A-1)*w.1*p.t*v+2*p.q*p.A*w.1*p.t^2

theorem Crash.coeffs (g : Crash p v) :
    p.j= -p.C*v^2+p.e*v+p.A*p.t+c₁ p/v-c₂ p/v^2 ∧
    p.e= 2*p.C*v+(c₁ p*v-2*c₂ p)/v^3 := by
  have hv := g.low.ne'
  have he := g.vanish
  unfold well at he
  constructor <;> field_simp
  · linarith only [he]
  linarith only [g.crit]

set_option maxHeartbeats 1500000 in
theorem Area.speed (h : Area p) (g : Crash p v) :
    Basin.speed p v (base p.direction)=v^2*(b₀ p+κ p*Basin.part p v) := by
  have hv := g.low.ne'
  have ha := h.pos.ne'
  have ht := h.bank.ne'
  have hA := (add_pos zero_lt_one h.pos).ne'
  have hr := (add_pos h.pos g.low).ne'
  simp only [Basin.speed,base,Params.direction,b₀,FourCycles.Variation.lam,κ,Basin.part,share]
  rw [p.R_expand ha,g.coeffs.1,g.coeffs.2]
  unfold c₁ c₂ Params.k Params.t
  generalize he : 1+2*p.q=z at ht ⊢
  field_simp
  rw [←he]
  ring

theorem speed_line (p : Params) (v : ℝ) (w b : Point) (u : ℝ) :
    speed p v (w+u • b).2=speed p v w.2+u*speed p v b.2 := by
  simp [speed];ring

theorem speed_bias (p : Params) (v : ℝ) : speed p v bias.2=v^2 := by simp [speed,bias]
theorem speed_rad (p : Params) (v : ℝ) : speed p v rad.2=0 := by simp [speed,rad]
theorem speed_shear (p : Params) (v : ℝ) : speed p v shear.2= -v^3 := by simp [speed,shear]

theorem Area.fast (h : Area p) (g : Crash p v) (s : ℝ) :
    Basin.speed p v (Joint.pivot p s).2=v^2*κ p*(Basin.part p v+s*v) := by
  unfold Joint.pivot
  simp only [sub_eq_add_neg,←neg_smul,speed_line,speed_bias,speed_shear]
  rw [show (Joint.pure p).2=base p.direction from rfl,h.speed g]
  ring

theorem Area.slow (h : Area p) (g : Crash p v) {m : Joint.Maps} {D : Point → ℝ} {u : Point}
    (hd : Joint.Regular m p D u) (hk : 0<κ p) (hb : 0<col D bias u)
    (hu : u.2=base p) (hz : D u=0) (hr : col D rad u=0) :
    Basin.speed p v (Joint.pure p).2*col D bias u<v^2*col D (Joint.pure p) u := by
  rw [show (Joint.pure p).2=base p.direction from rfl,h.speed g,mul_assoc]
  refine mul_lt_mul_of_pos_left (?_ : (b₀ p+κ p*Basin.part p v)*col D bias u<_) (sq_pos_of_pos g.low)
  exact (mul_lt_mul_of_pos_right (by linarith only [mul_lt_mul_of_pos_left (h.part g).2 hk]) hb).trans_le
    (comparison hd h g hu hz hr)

end Chambers.Ascend.Basin