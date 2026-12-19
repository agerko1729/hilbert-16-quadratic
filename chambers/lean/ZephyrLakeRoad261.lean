import ZephyrLakeDoor261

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

namespace Lake
variable {u:ℝ}
def fibre (p:Params) (u:ℝ):Set ℝ:={a|(u,a)∈area p}
theorem combine {a b s t:ℝ} (ha:0<a) (hb:0<b) (hs:0≤s) (ht:0≤t) (he:s+t=1):0<s*a+t*b:=by
  rcases hs.eq_or_lt with rfl|hs
  · rw [zero_add] at he;simpa [he] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos hs ha) (mul_nonneg ht hb.le)
theorem interval (p:Params) (u:ℝ):Convex ℝ (fibre p u):=by
  rintro a ⟨hu,ha,hA,h₁⟩ b ⟨_,hb,hB,h₂⟩ s t hs ht he
  change (u,s*a+t*b)∈area p
  refine ⟨hu,combine ha hb hs ht he,?_,?_⟩
  · rcases hA with hA|hA
    · exact .inl hA
    rcases hB with hB|hB
    · exact .inl hB
    right
    have hp:=combine (sub_pos.mpr hA) (sub_pos.mpr hB) hs ht he
    have hv:t=1-s:=by linarith only [he]
    rw [hv] at hp ⊢
    dsimp at hp ⊢
    linarith only [hp]
  intro y
  change 0<F p u (s*a+t*b) y
  rw [show F p u (s*a+t*b) y=s*F p u a y+t*F p u b y by
    rw [show t=1-s by linarith only [he]];unfold F;ring]
  exact combine (h₁ y) (h₂ y) hs ht he
theorem denom (h:Sun p) (hu:u∈Ioo 0 1):1+p.q<1+2*p.q-p.q*u:=by
  linarith only [mul_pos h.left (sub_pos.mpr hu.2)]
theorem middle (h:Sun p) (hu:u∈Ioo 0 1):mid p u∈fibre p u:=by
  have hq:=h.left
  have hk:0<1+p.q:=by positivity
  have ha:=hk.trans (denom h hu)
  have hh:0<mid p u:=div_pos hk ha
  have hn:mid p u<1:=(div_lt_one ha).mpr (denom h hu)
  refine ⟨hu,hh,?_,?_⟩
  · by_cases hr:1/3<p.q
    · exact .inl hr
    right
    change (1+2*p.q)*(1+mid p u)<5
    linarith only [mul_pos (show 0<1+2*p.q by positivity) (sub_pos.mpr hn),le_of_not_gt hr]
  intro y
  change 0<F p u (mid p u) y
  have hv:(1+2*p.q-p.q*u)*mid p u=1+p.q:=mul_div_cancel₀ _ ha.ne'
  rw [F,hv,sub_self,zero_mul,zero_add]
  have ht:0<p.t:=by unfold Params.t;positivity
  have hc:=neg_pos.mpr h.down
  have hs:=hu.1
  positivity
theorem path (h:Sun p):IsPathConnected (area p):=by
  let W:=fun u=>(u,mid p u)
  let B:=Ioo (0:ℝ) 1
  have hh:ContinuousOn W B:=by
    intro u hu;apply ContinuousAt.continuousWithinAt
    have ht:1+2*p.q-p.q*u≠0:=((add_pos zero_lt_one h.left).trans (denom h hu)).ne'
    unfold W mid;fun_prop
  have hm: (1/2:ℝ)∈B:=by norm_num [B]
  have hb:=((convex_Ioo (0:ℝ) 1).isPathConnected ⟨_,hm⟩).image' hh
  have hs:W '' B⊆area p:=image_subset_iff.mpr fun u hu=>middle h hu
  refine ⟨W (1/2),middle h hm,?_⟩
  rintro ⟨u,a⟩ ha
  have hj:JoinedIn (area p) (W (1/2)) (W u):=(hb.joinedIn _ (mem_image_of_mem W hm) _ (mem_image_of_mem W ha.1)).mono hs
  let Z:=fun x:ℝ=>(u,x)
  have hk:ContinuousOn Z (fibre p u):=by unfold Z;fun_prop
  have hR:=((interval p u).isPathConnected ⟨_,middle h ha.1⟩).image' hk
  exact hj.trans ((hR.joinedIn _ (mem_image_of_mem Z (middle h ha.1)) _ (mem_image_of_mem Z ha)).mono
    (image_subset_iff.mpr fun _ hx=>hx))
theorem road (h:Sun p):IsPreconnected (site p '' area p):=by
  refine ((path h).image' ?_).isConnected.2
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have ht:=hu.1.1.ne'
  unfold site Arch.chart rent root
  fun_prop
end Lake

end Zephyr
end Chambers.Ascend.Dune
