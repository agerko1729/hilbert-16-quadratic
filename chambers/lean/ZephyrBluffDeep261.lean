import ZephyrBrookRelease261
import ZephyrBluffRide261
import ZephyrBluffPress261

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
variable {c : Params} {z : Plane} 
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

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
theorem deep (h:High p) (hp:Good p) (ht:Touch 1 true f (codeP p)) (hc:¬circuit (model p)):Home f:=by
  let g:Air p:=⟨hp,h.angle,h.pole⟩
  obtain ⟨R,k,_⟩:=ht.moor (by simpa using hp) g.height (by simpa using hc) (by simpa using g.top)
  have hk:Dock p (vertex p) R:=by simpa only [Shelf.recover] using k
  obtain ⟨a⟩:=air_scene g
  have hK:Dock (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point] using hk
  have hw: (param (codeP p)).field.trace (a.mark (codeP p))=0:=by simpa [a.point] using (hp.rest h.pole).weak
  obtain ⟨L,hL,hs⟩:=seed (by simpa using hp.rest h.pole) (by simpa using h.bright) a.smooth
    (by simpa using a.point) (by simpa using g) hK
  have hF:∀ᶠw in 𝓝 (codeP p,p.A),Frame a L R w:=by
    have hd:∀ᶠw in 𝓝 (codeP p),Dock (param w) (a.mark w) R:=
      ((hK.near a.smooth hw).and a.solved).mono fun _ hu=>hu.1 hu.2
    filter_upwards [continuousAt_fst.eventually hd,continuousAt_fst.eventually hs,sweep a h hk ht hL.1] with w hD hS hg
    refine ⟨hD,hS.1,?_⟩
    intro hv x hx hh
    have hQ:=hS.2 hv x hx hh
    exact ⟨hQ,hg x ⟨hQ.le,(hD.free _ hx).le⟩ hx⟩
  let F:=fun v:Shelf.Site×ℝ=>(shift p v.1 v.2,v.2)
  have hJ:ContinuousAt F (codeP p,p.A):=by
    unfold F shift
    have ha:ContinuousAt (fun v:Shelf.Site×ℝ=>road p v.2) (codeP p,p.A):=(h.smooth le_rfl).comp_of_eq continuousAt_snd rfl
    fun_prop
  have he:F (codeP p,p.A)=(codeP p,p.A):=by simp only [F,shift,sub_self,zero_add,h.first hp]
  obtain ⟨S,hS,V,hV,hsub⟩:=mem_nhds_prod_iff.mp (hJ.eventually (he.symm ▸ hF))
  obtain ⟨α,β,hu,hb⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨T,h₁,h₂⟩:=exists_between hu.2
  have hframe (v) (hv:v∈S) (t) (ht:t∈Icc p.A T):Frame a L R (shift p v t,t):=
    hsub (a:=(v,t)) ⟨hv,hb ⟨hu.1.trans_le ht.1,ht.2.trans_lt h₂⟩⟩
  apply h.release hp h₁
  · intro t htt
    rw [run,Shelf.record]
    have e:shift p (codeP p) t=road p t:=by simp [shift]
    rw [←e]
    have ha:ContinuousAt (fun v=>shift p v t) (codeP p):=by unfold shift;fun_prop
    intro hn
    obtain ⟨v,hv,hs,hy⟩:=(ht.and_eventually ((show ∀ᶠv in 𝓝 (codeP p),v∈S from hS).and (ha.eventually hn))).exists
    exact hy (ride h hp hL.1 hv (hframe v hs) t htt)
  have hv:Frame a L R (road p T,T):=by
    simpa [shift] using hframe (codeP p) (mem_of_mem_nhds hS) T ⟨h₁.le,le_rfl⟩
  exact hv.dock.safe
end Bluff

end Zephyr
end Chambers.Ascend.Dune
