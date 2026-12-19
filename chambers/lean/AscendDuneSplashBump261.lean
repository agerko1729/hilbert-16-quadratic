import AscendDuneSplashEdit261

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

theorem core (u:Flight p) (hp:0<p.A) (hv:v∈u.swept) (he:f₀ p v.1=0):0<gain p v:=by
  have hw:v.1=wing p.A:=(eq_div_iff (ne_of_gt (add_pos zero_lt_one hp))).mpr (by unfold f₀ at he;linarith only [he])
  have hh:=tangent_eq u hp hv hw
  have hs:v=(wing p.A,u.tangent p.A,v.2.2):=Prod.ext hw (Prod.ext hh rfl)
  apply pos_of_mul_pos_right (a:=(1+p.A)^2) _ (sq_nonneg _)
  rw [hs,gain_eq hp,sub_self,zero_div,zero_mul,zero_sub]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (by linarith)) (by positivity)) (u.run_pos hp))
theorem allowance (u:Flight p) (hp:0<p.A) (hk:0<k):
    ∃c r,0<r∧∀v∈u.swept,r≤k*(f₀ p v.1)^2+c*gain p v:=by
  let H:=fun z:ℝ×Base=>k*(f₀ p z.2.1)^2+z.1*gain p z.2
  have hc:Continuous H:=by unfold H gain f₀ f₁;fun_prop
  have h:∀ᶠt in 𝓝 (0:ℝ),∀v∈u.swept,0<t → 0<H (t,v):=by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro v hv
    by_cases he:f₀ p v.1=0
    · have hn:=core u hp hv he
      have hg:Continuous (fun z:ℝ×Base=>gain p z.2):=by unfold gain f₀ f₁;fun_prop
      filter_upwards [hg.continuousAt.eventually_mem (Ioi_mem_nhds hn)] with z hz ht
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos ht hz)
    have hh:0<H (0,v):=by simp [H,mul_pos hk (sq_pos_of_ne_zero he)]
    exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ h _=>h)
  obtain ⟨c,hc',hv⟩:=(eventually_mem_nhdsWithin.and
    (h.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  have hm:Continuous (fun v=>H (c,v)):=hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv',hl⟩:=u.swept_compact.exists_isMinOn ⟨_,u.sheet_mem zero_lt_one⟩ hm.continuousOn
  exact ⟨c,H (c,v),hv _ hv' hc',fun _ h=>hl h⟩

def Press (u:Flight p) (k:ℝ) (d:Base) :=∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)^2≤k*y^2+l.act d y
theorem bump (l:Lift u) (hp:0<p.A) (hk:0<k)
    (hh:∀y,0<y→ k*(p.A-y)^2≤k*y^2+l.act d y):Press u k d:=by
  obtain ⟨c,r,hr,ha⟩:=allowance u hp hk
  refine ⟨lift l c,r,hr,fun y hy=>?_⟩
  have hw:=mul_le_mul_of_nonneg_right (ha _ (u.sheet_mem hy)) (sq_nonneg (1+y))
  have he:(k*(f₀ p (u.sheet y).1)^2+c*gain p (u.sheet y))*(1+y)^2=
      k*(p.A-y)^2+c*((1+y)^2*gain p (u.sheet y)):=by
    change (k*(f₀ p (wing y))^2+_)*_=_
    unfold f₀ wing;field_simp;ring
  rw [he] at hw
  rw [edit l c hy]
  linarith only [hw,hh _ hy]
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
