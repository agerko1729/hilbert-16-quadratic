import DuneFirLow261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

open Arch (depthW)
theorem congr_point (hq:c.q=p.q) (hC:c.C=p.C):point c a b=point p a b:=by
  unfold point chart Params.t;rw [hq,hC]
def edge (z q:ℝ):=rail (Arch.axis z q) (port (Arch.axis z q))
theorem edge_self (h:Sun p):edge (depthW p) p.q=rail p (port p):=by
  let c:=Arch.axis (depthW p) p.q
  have hv:c.C=p.C:=Arch.restore h
  have hq:c.q=p.q:=rfl
  have ht:c.θ=p.θ:=by unfold Params.θ Params.k;rw [hq,hv]
  have he:B c (port p)=B p (port p):=by rw [B,B,ht];rfl
  change point c (port p) (B c (port p))=_
  rw [he,congr_point hq hv];rfl
theorem edge_data (hz:t∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (1/3:ℝ) 1):High (edge t x):=by
  obtain ⟨h,he,_⟩:=Arch.axis_data hz ⟨lt_trans (by norm_num) hq.1,hq.2⟩
  obtain ⟨_,hd,hs⟩:=port_data h hq.1
  exact place h he hd (contained h hd he le_rfl) hs
theorem edge_cont (hz:t∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (1/3:ℝ) 1):ContinuousAt (fun r=>codeP (edge t r)) x:=by
  have h:=edge_data hz hq
  have hv:0<x:=h.left
  have hu:=sub_pos.mpr hq.2
  have hd:0<gapD (Arch.axis t x) (port (Arch.axis t x)):=sub_pos.mpr h.tail
  have hb:ContinuousAt (fun r=>B (Arch.axis t r) (port (Arch.axis t r))) x:=by
    unfold B;apply ContinuousAt.div
    rotate_left 2
    · exact hd.ne'
    · simp only [port,Arch.axis,Params.θ,Params.k];fun_prop (disch:=positivity)
    simp only [gapD,port,Arch.axis,Params.k];fun_prop (disch:=positivity)
  simp only [edge,rail,Arch.recorded,chart]
  have hk:ContinuousAt (fun r=>port (Arch.axis t r)) x:=by unfold port Arch.axis Params.k;fun_prop (disch:=positivity)
  have hc:ContinuousAt (fun r=>(Arch.axis t r).C) x:=by unfold Arch.axis;fun_prop (disch:=positivity)
  have ht:ContinuousAt (fun r=>(Arch.axis t r).t) x:=by unfold Arch.axis Params.t;fun_prop (disch:=positivity)
  have hq':ContinuousAt (fun r=>(Arch.axis t r).q) x:=continuousAt_id
  fun_prop
theorem edge_big (hz:t∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (1/3:ℝ) 1):
    ∃q∈Ioo (1/3:ℝ) x,Big (edge t q):=by
  let F:=fun q=>reserve (Arch.axis t q) (port (Arch.axis t q))
  have hu:0<F (1/3):=by
    obtain ⟨h,he,_⟩:=Arch.axis_data (x:=1/3) hz (by norm_num)
    exact reserve_pos h he (by norm_num [gapD,port,Arch.axis,Params.k]) h.pos
  have hc:ContinuousAt F (1/3):=by
    simp only [F,reserve,budget,gapD,port,Arch.axis,Params.θ,Params.k]
    fun_prop (disch:=norm_num)
  obtain ⟨q,hq',he⟩:=((show ∀ᶠq in 𝓝[>] (1/3:ℝ),q∈Ioo (1/3:ℝ) (min (1/2) x) from
    Ioo_mem_nhdsGT (lt_min (by norm_num) hq.1)).and
    ((hc.eventually_mem (Ioi_mem_nhds hu)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hs,hw⟩:=lt_min_iff.mp hq'.2
  have h:=edge_data hz ⟨hq'.1,hw.trans hq.2⟩
  have hd:Sun (Arch.axis t q):= (Arch.axis_data hz ⟨h.left,h.right⟩).1
  have hp:=port_data hd hq'.1
  exact ⟨q,⟨hq'.1,hw⟩,h,hp.1,hs.le,enough hd hp.2.1 he⟩
end Chambers.Ascend.Dune.Glade.Fir