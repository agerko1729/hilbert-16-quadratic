import AscendDuneBoomEnd261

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

def f₀ (p:Params) (w:ℝ):=p.A*(1-w)-w
def f₁ (p:Params) (w:ℝ):=w*(w-(1+2*p.A)*(1-w))
def lift (l:Lift u) (a:ℝ):Lift u where
  f y:=l.f y+a*((p.A-y)/(1+y)^2)
  g y:=l.g y+a*(y*(y-(1+2*p.A))/(1+y)^3)
  slope y hy:=by
    have hv:HasDerivAt (fun y=>(p.A-y)/(1+y)^2) ((y-(1+2*p.A))/(1+y)^3) y:=by
      apply (((hasDerivAt_const y p.A).fun_sub (hasDerivAt_id' y)).fun_div
        (((hasDerivAt_id' y).const_add 1).fun_pow 2) (show (1+y)^2≠0 by positivity)).congr_deriv
      norm_num;field_simp;ring
    apply ((l.slope y hy).fun_add (hv.const_mul a)).congr_deriv
    field_simp
  bounded:=by
    obtain ⟨B,hB⟩:=l.bounded
    have hc:Continuous (fun w:ℝ=>max |a*f₀ p w| |a*f₁ p w|):=by unfold f₀ f₁;fun_prop
    obtain ⟨w,hw,hM⟩:=(isCompact_Icc:IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ hc.continuousOn
    refine ⟨B+max |a*f₀ p w| |a*f₁ p w|,fun y hy=>?_⟩
    have h₁:(1+y)*(l.f y+a*((p.A-y)/(1+y)^2))=(1+y)*l.f y+a*f₀ p (wing y):=by
      unfold f₀ wing;field_simp;ring
    have h₂:(1+y)*(l.g y+a*(y*(y-(1+2*p.A))/(1+y)^3))=(1+y)*l.g y+a*f₁ p (wing y):=by
      unfold f₁ wing;field_simp;ring
    rw [h₁,h₂]
    have he:=hM (Ioo_subset_Icc_self (Flight.wing_range hy))
    exact ⟨(abs_add_le _ _).trans (add_le_add (hB y hy).1 ((le_max_left _ _).trans he)),
      (abs_add_le _ _).trans (add_le_add (hB y hy).2 ((le_max_right _ _).trans he))⟩

def gain (p:Params) (v:Base):=
  let w:=v.1
  let m:=v.2.1
  let n:=v.2.2
  let t:=1-w
  t*(f₀ p w*((1-2*p.k*m-n)*w^2+(1-p.A+(2*p.q-1)*off p)*w*t-(Bautin.Sky.g p+2*p.q*Bautin.Sky.dip p)*t^2)
    -f₁ p w*(m*w^2+off p*w*t+(Bautin.Sky.g p-Bautin.Sky.dip p)*t^2))
theorem gain_eq (hy:0<y) (m n:ℝ):
    (1+y)^2*gain p (wing y,m,n)=
      (p.A-y)/(1+y)^2*(Rm p m y-n*y^2)-y*(y-(1+2*p.A))/(1+y)^3*Flight.run p m y:=by
  unfold gain f₀ f₁ wing Flight.run Rm;dsimp;field_simp;ring
theorem edit (l:Lift u) (a:ℝ) (hy:0<y):
    (lift l a).act d y=l.act d y+a*((1+y)^2*gain p (u.sheet y)):=by
  rw [Flight.sheet,gain_eq hy]
  unfold Lift.act signal lift;dsimp;ring
theorem tangent_eq (u:Flight p) (hy:0<y) (hv:v∈u.swept) (he:v.1=wing y):v.2.1=u.tangent y:=by
  obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp hv
  choose a ha hA using hz
  let H:=fun x:ℝ=>x/(1-x)
  have hh {x:ℝ} (hx:0<x):H (wing x)=x:=by unfold H;rw [Flight.wing_id hx];unfold wing;field_simp
  have h₁:ContinuousAt H v.1:=by
    have hn:=sub_ne_zero.mpr (he.trans_lt (Flight.wing_range hy).2).ne'
    unfold H;fun_prop
  have h₂:Tendsto a atTop (𝓝 y):=by
    have hz:=h₁.tendsto.comp ht.fst_nhds
    rw [he,hh hy] at hz
    exact hz.congr' (Eventually.of_forall fun n=>by simp only [Function.comp_apply,←hA n,Flight.sheet,hh (ha n)])
  exact tendsto_nhds_unique ht.snd_nhds.fst_nhds
    (((u.tangent_rate hy).continuousAt.tendsto.comp h₂).congr' (Eventually.of_forall fun n=>congrArg (fun z:Base=>z.2.1) (hA n)))
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
