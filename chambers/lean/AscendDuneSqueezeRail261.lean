import AscendDuneSqueezeStart261
import AscendDuneSplashLight261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Squeeze
open Bautin.Sky (slope Canopy res_expand)
local notation "N"=>Bautin.Sky.slope

def Hollow (p:Params):Prop:=res p (slow p) 0<0 ∧ railB p (slow p)<0
def Sight (p:Params) (m:Plane):Prop:=res p (slow p) p.A<0 ∧ 0<Flight.run p (slow p) m.2
theorem sight (h:Up p):Sight p (vertex p):=force h (root h.toSun).1
theorem hollow (h:Sight p m) (w:LargerSide p) (u:Flight p.flipped):Hollow p:=by
  let a:=slow p
  have hs:N u.b=a:=match_slope (sky w.mirror) u
  obtain ⟨hh,he⟩:=Wall.nonpos u
  rw [hs] at hh he
  have hK:res p a p.A=railB p a*p.A+res p a 0:=by
    rw [res_expand,show railA p a=0 from (root (sky w)).1,zero_mul,zero_add]
  have hn:res p a p.A<0:=h.1
  rw [hK] at hn
  have hW:Wall.gain p.flipped a<0:=hh.lt_of_ne (by
    intro h
    have hv:Wall.Level p a:=(he h).to_front w
    rw [hv.start,hv.middle,zero_mul,zero_add] at hn;exact hn.false)
  rw [Wall.flip w,div_lt_iff₀ (pow_pos w.pos _),zero_mul,neg_lt_zero] at hW
  rcases mul_pos_iff.mp hW with hv|hv
  · exact (hn.not_ge (add_pos (mul_pos hv.2 w.pos) hv.1).le).elim
  exact hv

def awning (h:Hollow p) (w:LargerSide p):Canopy p where
  region:=w
  s:=slow p
  small:=(root (sky w)).2
  tangent _:=slow p
  ratioTerm _:=0
  tangent_rate _:=by simpa using hasDerivAt_const _ (slow p)
  tangent_bound:=⟨|slow p|+1,by positivity,fun _ _=>le_add_of_nonneg_right zero_le_one⟩
  ratio_bound:=⟨1,zero_lt_one,fun _ _=>by simp⟩
  end_high:=tendsto_const_nhds
  ratioTerm_high:=tendsto_const_nhds
  strict y hy:=by
    rw [res_expand,(root (sky w)).1,zero_mul,zero_add,zero_mul]
    exact add_neg (mul_neg_of_neg_of_pos h.2 hy) h.1
def label (w:Shelf.Site):=slow (param w)
theorem label_reg (h:Sun p):ContinuousAt label (codeP p):=by
  have hk:0<1-(codeP p).1.1:=h.k_pos
  unfold label slow Params.k Shelf.form;dsimp;fun_prop (disch:=positivity)
theorem rail_reg (h:Sun p):ContinuousAt (fun w=>railB (param w) (label w)) (codeP p) ∧
    ContinuousAt (fun w=>res (param w) (label w) 0) (codeP p) ∧
    ContinuousAt (fun w=>res (param w) (label w) (param w).A) (codeP p):=by
  have hr:=label_reg h
  have hk:0<(codeP p).1.1:=h.left
  simp only [railB,res,off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,Shelf.form]
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch:=positivity)
theorem run_reg (h:Sun p):ContinuousAt (fun w:Shelf.Site×Plane=>Flight.run (param w.1) (label w.1) w.2.2) (codeP p,m):=by
  have hr:ContinuousAt (fun w:Shelf.Site×Plane=>label w.1) (codeP p,m):=(label_reg h).comp (f:=fun w:Shelf.Site×Plane=>w.1) (x:=(codeP p,m)) continuousAt_fst
  have hk:0<(codeP p,m).1.1.1:=h.left
  simp only [Flight.run,off,Bautin.Sky.dip,Bautin.Sky.g,Shelf.form]
  fun_prop (disch:=positivity)
theorem Sight.near (hs:Sight p m) (h:Sun p):∀ᶠw in 𝓝 (codeP p,m),Sight (param w.1) w.2:=by
  have h₁:res (param (codeP p)) (label (codeP p)) (param (codeP p)).A<0:=by simpa [label] using hs.1
  have h₂:0<Flight.run (param (codeP p)) (label (codeP p)) m.2:=by simpa [label] using hs.2
  exact (continuousAt_fst.eventually ((rail_reg h).2.2.eventually_mem (Iio_mem_nhds h₁))).and
    ((run_reg h).eventually_mem (Ioi_mem_nhds h₂))
theorem Hollow.near (hs:Hollow p) (h:Sun p):∀ᶠw in 𝓝 (codeP p),Hollow (param w):=by
  have h₁:res (param (codeP p)) (label (codeP p)) 0<0:=by simpa [label] using hs.1
  have h₂:railB (param (codeP p)) (label (codeP p))<0:=by simpa [label] using hs.2
  exact ((rail_reg h).2.1.eventually_mem (Iio_mem_nhds h₁)).and ((rail_reg h).1.eventually_mem (Iio_mem_nhds h₂))
end Squeeze
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
