import BautinRatio261

/-! The end values of the normalized force are L*(1-L),
where L is the normalized speed and is below 1/2. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
open FourCycles.Saddle (S)
variable {p : Params} (u : Flight p)

def low (_ : Flight p) := p.q/(1+2*p.q)
def high := p.k*slope u.b
def rho (x : ℝ) := x*(1-x)

theorem from_west (h : p.saddleRange) :
    Tendsto u.base atBot atTop ∧ Tendsto u.pressure atBot (𝓝 (rho u.low)) ∧
    Tendsto u.pace atBot (𝓝 u.low) := by
  have hv := u.xy.add_const (g p)
  have hq := u.good.positive
  have ha := h.1
  have hp : 0<D p 0 1 := by simp [D];positivity
  have hh := u.limits (x:=u.y) (y:=fun _ => 1) (b:=1) (v:= -g p/(1+p.q)+g p)
    (fun _ => zero_lt_one) (fun t => (mul_one _).symm) u.bottom tendsto_const_nhds
    u.unbounded_bottom (by simpa only [v,one_pow,mul_one] using hv) hp (by simp [ha.ne'])
  have h₁ : weight p 0 1/D p 0 1=rho u.low := by
    simp [weight,D,g,rho,low]
    field_simp;ring
  have h₂ : (-g p/(1+p.q)+g p)/D p 0 1=u.low := by
    simp [D,g,low]
    field_simp;ring
  rwa [h₁,h₂] at hh

theorem toward_north :
    Tendsto u.base atTop atTop ∧ Tendsto u.pressure atTop (𝓝 (rho u.high)) ∧
    Tendsto u.pace atTop (𝓝 u.high) := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  let z := fun t => (u.y t)⁻¹
  have hz : Tendsto z atTop (𝓝 0) := u.top.inv_tendsto_atTop
  have hv : Tendsto (fun t => u.v t*(z t)^2) atTop (𝓝 (slope u.b)) := by
    have hh := u.ratio.add ((hz.pow 2).const_mul (g p))
    simp only [zero_pow two_ne_zero,mul_zero,add_zero] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    have hn := (u.pos t).ne'
    dsimp [v,z];field_simp
  have hs : Tendsto (fun t => S p (u.y t)/(1:ℝ)^2) atTop atTop := by
    simpa only [one_pow,div_one,S,comp_def] using (tendsto_rpow_atTop hk).comp u.top
  have hp : 0<D p 1 0 := by simp [D,hk]
  have hh := u.limits (x:=fun _ => 1) (y:=z) (a:=1) (v:=slope u.b)
    (fun t => inv_pos.mpr (u.pos t)) (fun t => (mul_inv_cancel₀ (u.pos t).ne').symm)
    tendsto_const_nhds hz hs hv hp (by norm_num)
  have h₁ : weight p 1 0/D p 1 0=rho u.high := by
    simp [weight,D,rho,high]
    rw [←(u.north.shape hk u.good.endneg).2.1];ring
  have h₂ : slope u.b/D p 1 0=u.high := by simp [D,high,mul_comm]
  rwa [h₁,h₂] at hh

theorem compare (ht : p.θ≠0) :
    0<(rho u.high-rho u.low)*(u.high-u.low) := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  have hh := u.north.shape hk u.good.endneg
  have he : rho u.high-rho u.low= -p.k*p.θ := by
    unfold high low rho Params.θ
    rw [←hh.2.1]
    field_simp
    ring
  have hd : u.high-u.low≠0 := by
    intro heq
    apply mul_ne_zero (neg_ne_zero.mpr hk.ne') ht
    rw [←he,sub_eq_zero.mp heq,sub_self]
  have hl : u.low<1/2 := by unfold low;rw [div_lt_iff₀ (show 0<1+2*p.q by positivity)];linarith
  have hu : u.high<1/2 := by unfold high;linarith only [hh.2.2.1]
  have hv := mul_pos (sq_pos_of_ne_zero hd) (show 0<1-u.high-u.low by linarith)
  unfold rho;linarith only [hv]
end Chambers.Bautin.Sky.Flight
