import SpringSaddle261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Basin.Vale.Scalar (air air_pos channel channel_D stream_up)
open Tests (chart)
open FourCycles.Perko.Chart (scaled scaled_velocity periodic_energy y_velocity)
variable {L:Loop (chart p).field}
def rain (p:Raw) (s:ℝ):=(chart p).damping s*air (-p.q) s/s
def tide (p:Raw):=channel 1 0 (rain p)
theorem wet (hy:0<y):HasDerivAt (tide p) (rain p y) y:=by
  have hs (s:ℝ) (hs:0<s):ContDiffAt ℝ 2 (rain p) s:=by
    unfold rain air FourCycles.Perko.Chart.damping;fun_prop (disch:=positivity)
  simpa [tide,air] using (channel_D (k:=0) zero_lt_one hs hy)
theorem gain_eq (h:Law p M N) (hy:0<y):(chart p).damping y=gain M N p.B y:=by
  unfold FourCycles.Perko.Chart.damping chart gain gate
  dsimp only
  rw [h.first,h.second]
  field_simp;ring
theorem well_eq (p:Raw) (y:ℝ):(chart p).R y=well p y:=by
  simp [FourCycles.Perko.Chart.R,FourCycles.Perko.Chart.field,chart,Poly.eval,well,eqX,vel,hom,Raw.make];ring
theorem rising_tide (h:Law p M N) (hl:0<x) (hu:x<y) (hs:∀z∈Ioo x y,0<gain M N p.B z):tide p x<tide p y:=by
  apply stream_up (fun _ h=>wet h) hl hu
  intro z hz
  rw [rain,gain_eq h (hl.trans hz.1)]
  exact div_pos (mul_pos (hs z hz) (air_pos ..)) (hl.trans hz.1)
theorem stable_tide (p:Raw) (N t:ℝ):tide (slide p N t)=tide p:=rfl
theorem adjusted (hh:∀t,0<(L.z t).2) (c:ℝ):∃E:ℝ→ℝ,Periodic E L.T ∧ ∀t,HasDerivAt E
    (-air (-p.q) (L.z t).2*well p (L.z t).2*(tide p (L.z t).2-c)) t:=by
  obtain ⟨a,ha,da⟩:=periodic_energy L
  let b:=fun t=>tide p (L.z t).2-c
  let u:=scaled L
  have hb:Periodic b L.T:=fun t=>by unfold b;rw [L.per t]
  have hu:Periodic u L.T:=by
    intro t
    unfold u scaled Perko.Chart.u Perko.Chart.v Perko.Chart.y
    rw [L.per t]
  let E:=fun t=>a t-b t*u t+b t*b t/2
  refine ⟨E,fun t=>by unfold E;rw [ha t,hb t,hu t],fun t=>?_⟩
  have hd:HasDerivAt b ((chart p).damping (L.z t).2*u t) t:=by
    apply (((wet (p:=p) (hh t)).comp t (y_velocity L t)).sub_const c).congr_deriv
    unfold rain u scaled air
    change _/ (L.z t).2*((L.z t).2*_) = _
    rw [←mul_assoc,div_mul_cancel₀ _ (hh t).ne',mul_assoc];rfl
  have hx:=scaled_velocity L t
  rw [well_eq] at hx
  change HasDerivAt u ((chart p).damping (L.z t).2*u t+air (-p.q) (L.z t).2*well p (L.z t).2) t at hx
  apply (((da t).fun_sub (hd.fun_mul hx)).fun_add ((hd.fun_mul hd).div_const 2)).congr_deriv
  dsimp only [b,u,Perko.Chart.y];ring
end Chambers.Rock.Spring