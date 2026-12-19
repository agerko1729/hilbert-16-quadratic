import ZephyrLane261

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

namespace Lane
open Sheet
def take (f:Coeff):Params:=⟨f 3,f 5,1-f 1,f 2,f 0⟩
@[simp] theorem take_model (p:Params):take (model p)=p:=by simp [take,model]
def unfoldSite (w:Hopf.Mark):=codeP (take w.1)
@[simp] theorem foldSite (v:Shelf.Site):unfoldSite (zmark v)=v:=by simp [unfoldSite,zmark]
theorem reg_fold (h:Sun (param v)):ContinuousAt unfoldSite (zmark v):=by
  have hp:0<(zmark v).1 3:=h.left
  unfold unfoldSite
  simp only [take,Shelf.code,Fence.Two.rise,Ascend.height,Ascend.ceiling,Ascend.base,Params.t]
  fun_prop (disch:=positivity)
theorem fills (h:Sun (param v)) (hs:Restrict.StepsIn (ringAt v.1) (sign b) (n+1) (zmark v))
    (hc:Hopf.Clean (model (param v)) (vertex (param v))):
    ∃ᶠw in 𝓝 v,w.1=v.1∧Rig (n+1) b (param w):=by
  intro hn
  have har: Tendsto unfoldSite (𝓝 (zmark v)) (𝓝 v):=by simpa using (reg_fold h).tendsto
  obtain ⟨⟨f,m⟩,⟨⟨w,hw,h,hy,he⟩,hu⟩,hk⟩:=((Restrict.reaches hs hc).and_eventually (har.eventually hn)).exists
  change model (param w)=f at he
  subst f
  simp only [unfoldSite,take_model,Shelf.record] at hk
  exact hk ⟨hw,h.rig hy hu⟩
def key:=root false
theorem keys:∃ᶠv in 𝓝 key,(param v).θ=0 ∧ Rig 1 true (param v):=by
  have h:=tip false
  intro hn
  obtain ⟨t,ht,hg,hk⟩:=((sign_freq false).and_eventually (changeA_reg.eventually
    (h.good.near.and (eventually_eventually_nhds.mpr hn)))).exists
  let v:=changeA key t
  have he:(param v).θ=0:=h.tie
  have hh:v.2.2.2=0:=h.height
  have hl:Equal.Level (param v):=⟨hg.toSun,(hg.sheet hh).pole,he,hg.away⟩
  have hm:Bautin.Sky.Mismatch (param v):=Equal.half_hi hl rfl (le_add_of_nonneg_right ht.le)
  obtain ⟨u,⟨hu,hr⟩,hN⟩:=((fills (n:=0) hg.toSun (h.turn (b:=true) hg ht) (fresh hg hh he hm)).and_eventually hk).exists
  have hv:(param u).θ=(param v).θ:=by unfold Params.θ Params.k Shelf.form;dsimp;rw [hu];rfl
  exact hN ⟨hv.trans he,hr⟩
end Lane

end Zephyr
end Chambers.Ascend.Dune
