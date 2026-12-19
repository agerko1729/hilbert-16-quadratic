import AscendDuneStroke261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
open Bautin.Sky.Press (leaning sun_rate)
open Bautin.Sky.Pull (edited)
variable {i:ℝ}
theorem step {g:ℝ→ℝ} (hg:HasDerivAt g a 0) (hh:a<r) (M:ℝ) :
    ∀ᶠt in 𝓝[>] (0:ℝ),g t+t^2*M<g 0+t*r := by
  have h:=hasDerivAt_id' (0:ℝ)
  have ht:=((h.mul_const r).const_add (g 0)).fun_sub (hg.fun_add ((h.fun_pow 2).mul_const M))
  simp only [one_mul,mul_zero,mul_one,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,zero_mul,add_zero] at ht
  have hz:=eventually_nhdsWithin_sign_eq_of_deriv_pos (ht.deriv.trans_gt (sub_pos.mpr hh)) (by simp)
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht hs
  exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hs))))

theorem slip (h:Level c) (hg:Good c) (u:Flight c) (i a:ℝ) :
    ∀ᶠt in 𝓝 (0:ℝ),0<Flight.run (line c (time c i t))
      (edited u.tangent (leaning u a) (i*t) (time c i t)) (time c i t) := by
  have ht:= (timeD c i).continuousAt
  have hs:= (u.tangent_rate h.pos).continuousAt
  have hu:= (sun_rate u h.toSun (hg.rest h.weak).flat h.pos a).continuousAt
  rw [←time_zero c i] at hu hs
  have hs:=hs.comp ht
  have hu:=hu.comp ht
  let F:=fun t=>Flight.run (line c (time c i t))
      (edited u.tangent (leaning u a) (i*t) (time c i t)) (time c i t)
  have hp:0<F 0 := by simpa [F,identity h,edited] using u.run_pos h.pos
  have hv:ContinuousAt F 0:=by
    dsimp [F,Flight.run,Bautin.Sky.off,Bautin.Sky.g,Bautin.Sky.dip,line,chart,Shelf.form,edited]
    fun_prop
  exact hv.eventually_mem (Ioi_mem_nhds hp)
theorem pushed (h:Level c) (hg:Good c) (hr:room c c.A≠0)
    (hi:0 < i*(c.q*c.A-c.k)) :
    ∃b:ℝ,0<b ∧ ∀d M:ℝ,0<d → ∀ᶠt in 𝓝[>] (0:ℝ),
    (line c (time c i t)).e<c.e+t*(i*(Bautin.Sky.Press.V c).2.1+d) ∧
    (line c (time c i t)).j+t^2*M<c.j+t*(i*(Bautin.Sky.Press.V c).2.2-b) := by
  let b:=i*Shelf.grade c/(1+c.A)/2
  have hb:0<b:=by
    have ha:=h.pos
    have hn:0 < i*Shelf.grade c:=by
      rw [(hg.rest h.weak).grade,score,h.tie,mul_zero,add_zero,←mul_assoc]
      exact mul_pos hi h.away
    dsimp only [b];positivity
  refine ⟨b,hb,fun d M hd=>?_⟩
  have hh:i*Shelf.rate c < i*(Bautin.Sky.Press.V c).2.2-b:=by
    unfold Shelf.rate b at *; rw [mul_sub,←mul_div_assoc];linarith only [hb]
  have he:=step (eD h hg hr i) (lt_add_of_pos_right _ hd) 0
  have hj:=step (jD h hg hr i) hh M
  simpa only [mul_zero,add_zero,time_zero,identity h] using he.and hj
end Sail
end Chambers.Ascend.Dune
