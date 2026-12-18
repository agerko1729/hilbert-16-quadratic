import BautinGraph261

/-! Energy differential equation on the whole rising flight. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
open FourCycles.Saddle (heightD W S)
open Wheel.Hyperbola (speed speed_prod speed_rate speed_cont)
open Wheel.Energy (E)
variable {p : Params} (u : Flight p) {s : ℝ}

def time (s : ℝ) := invFun u.y s

theorem back (t : ℝ) : u.time (u.y t)=t := leftInverse_invFun u.mono.injective t

theorem clock (hs : 0<s) : ContinuousAt u.time s ∧ u.y (u.time s)=s := by
  obtain ⟨r,hr⟩ := (u.bottom.eventually (gt_mem_nhds hs)).exists
  obtain ⟨T,hT,_,hh⟩ := Wheel.Escape.tail (u.mono.strictMonoOn (Ici r))
    (continuous_iff_continuousAt.mpr fun t => (u.dy t).continuousAt) u.top
  have hv (x) (hx : u.y r≤x) : u.time x=T x := by
    conv_lhs => rw [←(hh _ hx).2]
    exact u.back _
  refine ⟨?_,by rw [hv _ hr.le];exact (hh _ hr.le).2⟩
  apply hT.continuousAt.congr_of_eventuallyEq
  exact (lt_mem_nhds hr).mono fun _ h => hv _ h.le

theorem time_rate (hs : 0<s) : HasDerivAt u.time ((u.z (u.time s)).2*u.v (u.time s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse (u.clock hs).1 (u.dy _) (mul_pos (u.inner _) (u.positive _)).ne'
    ((lt_mem_nhds hs).mono fun _ ht => (u.clock ht).2)

def path (s : ℝ) := affine (u.z (u.time s))
def velocity (s : ℝ) := speed p (u.path s)

theorem model_eq (a : Plane) : p.field.eval a=vel (model p) a := field_eval (model p) a

theorem path_y (hs : 0<s) : (u.path s).2=s := (u.clock hs).2

theorem path_rate (hs : 0<s) :
    HasDerivAt u.path ((u.v (u.time s))⁻¹ • p.field.eval (u.path s)) s := by
  have hd := (u.arc.orbit.affine_rate (u.inner (u.time s)).ne').scomp s (u.time_rate hs)
  apply hd.congr_deriv
  rw [smul_smul,model_eq,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (u.inner _).ne',mul_one]
  rfl

theorem value (t : ℝ) : u.velocity (u.y t)=S p (u.y t)*u.v t/(u.y t)^2 := by
  rw [velocity,speed,model_eq,path,u.back,u.normal]
  rfl

theorem live (hs : 0<s) : 0<u.velocity s := by
  rw [←(u.clock hs).2,u.value]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (u.pos _) _) (u.positive _)) (sq_pos_of_pos (u.pos _))

theorem cont (hs : 0<s) : ContinuousAt u.velocity s :=
  (speed_cont p (show 0<(u.path s).2 from u.pos _)).comp (u.path_rate hs).continuousAt

theorem energy (hp : p.saddleRange) (hs : 0<s) (hn : s≠p.A) :
    HasDerivAt (E u.velocity) (heightD p s*(u.velocity s-W p s)) s := by
  have hy := u.path_y hs
  have hd := speed_rate hp (u.path_rate hs) (hy.symm ▸ hs) (hy.symm ▸ hn)
  have hprod := speed_prod p (u.path s) (hy.symm ▸ hs)
  have hv : (p.field.eval (u.path s)).2=u.v (u.time s) := by rw [model_eq,path,u.normal]
  rw [hy,hv] at hprod
  rw [hy] at hd
  have hh := (hd.pow 2).div_const 2
  apply hh.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,comp_apply]
  unfold velocity
  have he := (u.positive (u.time s)).ne'
  field_simp
  linear_combination (speed p (u.path s)-W p s)*hprod
end Chambers.Bautin.Sky.Flight
