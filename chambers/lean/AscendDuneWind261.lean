import AscendDuneBerth261
import NeutralDense261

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

namespace Wind
variable {t:ℝ}
def a (c:Params) (t:ℝ) := c.A+t*(1+2*c.q)^2
def s (c:Params) (t:ℝ) := 2/(1-c.A+Real.sqrt ((1-c.A)^2+4*a c t))
def go (c:Params) (t:ℝ) : Params :=
  ⟨c.q,c.C,1-s c t*(1-c.A),s c t*c.e,(s c t)^2*(c.j-t)⟩
def basis (r:ℝ) : Matrix2 := ((r,0),(0,r))

theorem radical (ht:0<a c t) : 0<1-c.A+Real.sqrt ((1-c.A)^2+4*a c t) := by
  nlinarith only [ht,Real.sq_sqrt (show 0≤(1-c.A)^2+4*a c t by positivity),
    Real.sqrt_nonneg ((1-c.A)^2+4*a c t)]
theorem ident (ht:0<a c t) : (s c t)^2*a c t=(go c t).A := by
  have hu:=radical ht
  have hv:=Real.sq_sqrt (show 0≤(1-c.A)^2+4*a c t by positivity)
  unfold go s;dsimp
  generalize he : Real.sqrt ((1-c.A)^2+4*a c t)=w at hu hv ⊢
  field_simp
  linarith only [hv]
theorem start (h:Sun c) : go c 0=c := by
  have he:s c 0=1 := by
    rw [s,a,zero_mul,add_zero,show (1-c.A)^2+4*c.A=(1+c.A)^2 by ring,
      Real.sqrt_sq (add_pos zero_lt_one h.pos).le]
    ring
  simp [go,he]
theorem reg (h:Sun c) : Tendsto (fun t=>codeP (go c t)) (𝓝 0) (𝓝 (codeP c)) := by
  have ht:=radical (show 0<a c 0 by simpa [a] using h.pos)
  have hs:ContinuousAt (s c) 0 := by unfold s a at *;fun_prop (disch:=positivity)
  have hv:ContinuousAt (fun t=>codeP (go c t)) 0 := by
    dsimp [Shelf.code,go,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
  simpa only [start h] using hv.tendsto

theorem push (h:Sun c) (ht:0<a c t) :
    Pushes (basis (s c t)) 0 (s c t • Unfold.drift (model c) t) (model (go c t)) := by
  have hs:0<s c t:=div_pos (by norm_num) (radical ht)
  apply Binest.push_vel
  · simp [basis,Affine.determinant,Affine.wedge,hs.ne']
  intro z
  have hz := ident ht
  have hh:=h.left
  dsimp [a,go] at hz
  ext <;> simp [vel,hom,Unfold.drift,basis,model,go,act]
  · ring
  field_simp
  linarith only [hz]

theorem often (h:Sun c) (hf:¬badFinite (model c)) (hn:¬circuit (model c))
    (ht:∃z,tr (model c) z≠0) :
    ∃ᶠw in 𝓝 (codeP c),(param w).θ=c.θ ∧ model (param w)∈U := by
  have hp:∀ᶠ t in 𝓝 (0:ℝ),0<a c t :=
    (show ContinuousAt (a c) 0 by unfold a;fun_prop).eventually_mem
      (Ioi_mem_nhds (by simpa [a] using h.pos))
  have hx := (equilibrium_hyperbolicity_persists hf h.infinity).and (Limit.no_circuit_near hf h.infinity hn)
  intro he
  obtain ⟨t,hd,⟨⟨h₁,h₂⟩,hc⟩,hb,he⟩ := ((Unfold.often ht).and_eventually
    (((Unfold.drift_limit _).eventually hx).and (hp.and ((reg h).eventually he)))).exists
  have hs:0<s c t:=div_pos (by norm_num) (radical hb)
  simp only [Shelf.recover] at he
  apply he
  refine ⟨rfl,(push h hb).regular.mpr ((scale_U hs.ne' _).mpr ((regular_iff _).mpr ?_))⟩
  rintro (h|h|h|h)
  · exact h₁ h
  · exact h₂ h
  · exact hd h
  exact hc h
end Wind
end Chambers.Ascend.Dune
