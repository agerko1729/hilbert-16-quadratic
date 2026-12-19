import AscendDuneGraphEnergy261
import AscendDuneGraphSlide261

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
open Duets (Limits Free Stem)
variable {R : ℝ}
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

def gainAt (u:Flight c) (a e y:ℝ):=Z u y+a*y*E u y/(y+e)+a*e*Q u y/(y+e)^2
theorem soften (u:Flight c) (h:Wide c) :∃a e b,0<a ∧ 0<e ∧ 0<b ∧ ∀ y,0<y→b≤gainAt u a e y:=by
  obtain ⟨a,b,ha,hb,hg⟩:=gain u h
  have hq:=h.left
  have hd:=h.a
  have hn:=h.npos
  let e:=b*a*c.q*dip c/(N c+b)^2
  have he:0<e:=by unfold e;positivity
  have he':e*(N c+b)^2=b*a*c.q*dip c:=div_mul_cancel₀ _ (by positivity)
  refine ⟨a,e,b/2,ha,he,half_pos hb,fun y hy=>?_⟩
  obtain ⟨hz,hr⟩:=floor u h hy
  have hh:=hg y hy
  have hc:(y+e)^2*gainAt u a e y=(y+e)*(y*(Z u y+a*E u y)+e*Z u y)+a*e*Q u y:=by
    unfold gainAt;field_simp;ring
  apply (mul_le_mul_iff_right₀ (show 0<(y+e)^2 by positivity)).mp
  rw [hc]
  have hv:0≤b/2*y^2-N c*e*y-(N c+b/2)*e^2+a*e*c.q*dip c:=by
    apply nonneg_of_mul_nonneg_right (a:=2*b) _ (by positivity)
    linarith only [sq_nonneg (b*y-N c*e),congrArg (fun t=>e*t) he',sq_nonneg ((N c+b)*e)]
  linarith only [hv,mul_nonneg (show 0≤(y+e)*e by positivity) hz,
     mul_le_mul_of_nonneg_left hh (show 0≤(y+e)*y by positivity),
     mul_le_mul_of_nonneg_left hr (mul_pos ha he).le]
def drag (a e y:ℝ):=1+a/(y+e)
def turn (a e y:ℝ):=a*y/(y+e)^2
def tip (u:Flight c) (a e s y:ℝ):=u.tangent y-s*drag a e y
def rateTerm (u:Flight c) (a e s y:ℝ):=u.ratioTerm y+s*turn a e y

theorem correction (u:Flight c) (h:Sun c) (a e:ℝ) (he:0<e) (hy:0<y):
    gainAt u a e y=(y-c.A)*(1+y)-drag a e y*((1-2*c.k*u.tangent y-u.ratioTerm y)*y^2+
    ((1-c.A)+(2*c.q-1)*off c)*y-Bautin.Sky.g c-2*c.q*dip c)-turn a e y*Q u y:=by
  have hq:=h.left
  unfold gainAt Z E r rD k w j N Q Flight.run drag turn Params.k off Bautin.Sky.dip Bautin.Sky.g
  field_simp;ring
theorem pressure (u:Flight c) (h:Sun c) (a e s t y:ℝ) (he:0<e) (hy:0<y):
    res (slide c (-t)) (tip u a e s y) y-rateTerm u a e s y*Flight.run (slide c (-t)) (tip u a e s y) y=
      (t-s)*(y-c.A)*(1+y)+s*gainAt u a e y+
      s^2*y^2*drag a e y*(turn a e y-c.k*drag a e y):=by
  have hh:u.ratioTerm y*Q u y=res c (u.tangent y) y:=div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [correction u h _ _ he hy]
  unfold tip rateTerm Q Flight.run res Params.k off Bautin.Sky.dip Bautin.Sky.g slide at *
  dsimp at *
  linear_combination -hh
end Stream.Graph

end Chambers.Ascend.Dune
