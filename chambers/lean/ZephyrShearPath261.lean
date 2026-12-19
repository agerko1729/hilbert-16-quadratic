import ZephyrShear261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

def base (p:Params) (t:ℝ):=p.A/(p.A+t)
def inc (p:Params) (t:ℝ):=t*(p.A+1+t)/p.A
def path (p:Params) (t:ℝ):Params:=
  ⟨p.q,(base p t)^2*p.C/(1+t)^2,(p.A+t)/(1+t),base p t*p.e/(1+t)^2,(p.j+inc p t*g p)/(1+t)^2⟩
variable (hp:Sun p) {t:ℝ}
include hp
theorem initial:path p 0=p:=by simp [path,base,inc,hp.pos.ne']
theorem amplify (ht:0≤t):(1+t)/base p t-1=inc p t:=by
  have ha:=hp.pos
  dsimp [base,inc];field_simp;ring
theorem thin (ht:0≤t):base p t≤1:=
  (div_le_one (add_pos_of_pos_of_nonneg hp.pos ht)).mpr (le_add_of_nonneg_right ht)
theorem stretch (ht:0<t):base p t<1+t:=(thin hp ht.le).trans_lt (lt_add_of_pos_right _ ht)
theorem sheared (ht:0≤t):Shear p (path p t) (1+t) (base p t):=by
  have ha:=hp.pos
  refine ⟨hp,div_pos ha (by positivity),(thin hp ht).trans (le_add_of_nonneg_right ht),rfl,?_,?_,?_,?_,?_⟩
  · dsimp [path,base];field_simp
  · dsimp [path];field_simp;ring
  · dsimp [path];field_simp
  · dsimp [path];field_simp
  · rw [amplify hp ht];dsimp [path];field_simp
theorem smooth (ht:0≤t):ContinuousAt (fun x=>codeP (path p x)) t:=by
  have ha:=hp.pos
  simp only [path,Shelf.code,Fence.Two.rise,Ascend.height,Ascend.ceiling,Ascend.base,Params.t,base,inc]
  fun_prop (disch:=positivity)
theorem climb (ht:0≤t) (he:t<x):inc p t < inc p x:=by
  apply div_lt_div_of_pos_right _ hp.pos
  nlinarith only [mul_pos (sub_pos.mpr he) (show 0<p.A+1+t+x by linarith only [ht,he,hp.pos])]
theorem reaches (hx:0<x):∃t>0,inc p t=x:=by
  have h₀:inc p 0<x:=by simpa [inc] using hx
  have h₁:x ≤ inc p x:=(le_div_iff₀ hp.pos).mpr (by nlinarith only [hx,sq_nonneg x])
  have hC:Continuous (inc p):=by unfold inc;fun_prop
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc hx.le hC.continuousOn ⟨h₀.le,h₁⟩
  exact ⟨t,ht.1.lt_of_ne (fun e=>h₀.ne (e ▸ he)),he⟩

end Zephyr
end Chambers.Ascend.Dune
