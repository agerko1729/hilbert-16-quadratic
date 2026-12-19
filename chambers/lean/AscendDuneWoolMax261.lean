import AscendDuneWoolSpool261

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

namespace Wool

theorem expands (h:Sun p) (hs:Side p) (ht:p.θ<0) (hu:Good (Field p z))
    (hz:z∈closure (meadow f p)) (hy:z.1≤p.A):∃w∈meadow f p,z.2<w.2:=by
  have ha:0<z.1:=hu.pos
  have hb:=hy.trans_lt (hs.2.trans (hierarchy h hs.1).2)
  have hv:z.1∈Ioo 0 (port p):=⟨ha,hb⟩
  let c:=Field p z
  have hd:room c c.A≠0:=((room_id h z.1).trans_gt (mul_pos h.k_pos (sub_pos.mpr hb))).ne'
  have hE:ratioB p z z.1=z.2:=by
    rw [←ratioB_eq h ha]
    exact (initial hd).trans (zeros h ha).2
  have hh:ContinuousAt (fun u:Plane×ℝ=>chart p u.2 (ratioB p u.1 u.2)) (z,z.1):=by
    have hv:=ratioB_reg h hv ha
    unfold chart;fun_prop
  have he:∀ᶠu:Plane×ℝ in 𝓝 (z,z.1),Good (point p u.2 (ratioB p u.1 u.2)):=by
    have hG:Good (param (chart p z.1 (ratioB p z z.1))):=by rw [hE];exact hu
    exact hh.eventually hG.near
  obtain ⟨S,hS,T,hT,hsub⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hI,hV⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨a,hA,hB⟩:=exists_between (max_lt ha hI.1)
  have hP:0<a:=(le_max_left ..).trans_lt hA
  have hl:l<a:=(le_max_right ..).trans_lt hA
  have hQ:z.2<ratioB p z a:=by
    rw [←hE,←ratioB_eq h ha]
    exact width_falls hu.toSun (ht.trans hu.away) hd ⟨hP,hB.trans hb⟩ hv hB
  have hR:ContinuousAt (fun w:Plane=>ratioB p w a) z:=
    (ratioB_reg h hv hP).comp (x:=z) (f:=fun w:Plane=>(w,a)) (continuousAt_id.prodMk continuousAt_const)
  have h₀:∀ᶠu:Plane in 𝓝 z,u∈S ∧ u.1∈Ioo a r ∧ z.2<ratioB p u a:=
    (show ∀ᶠu in 𝓝 z,u∈S from hS).and ((continuousAt_fst.eventually_mem (Ioo_mem_nhds hB hI.2)).and
      (hR.eventually_mem (Ioi_mem_nhds hQ)))
  obtain ⟨u,⟨huS,huI,huR⟩,hu⟩:=mem_closure_iff_nhds.mp hz _ h₀
  have hc:Side (Field p u):=⟨hs.1,hu.1.trans_lt hs.2⟩
  have hW:width (Field p u)=ratioB p u:=ratioB_eq h (hP.trans huI.1)
  have hM:=return_bud (s:=a) hu.2 hc huI.1.le (by
    intro x hx;rw [hW]
    exact hsub (a:=(u,x)) ⟨huS,hV ⟨hl.trans_le hx.1,hx.2.trans_lt huI.2⟩⟩)
  rw [hW] at hM
  exact ⟨(a,ratioB p u a),⟨hB.le.trans hy,hM⟩,huR⟩

theorem high (h:Bud f p) (hs:Side p) (B:ℝ):∃z∈meadow f p,B≤z.2:=by
  by_contra! hn
  have hu:=h.1.1.toSun
  have hw:=shape_support hu hn
  have hS:closure (mound f p)⊆closure (meadow f p):=closure_minimal inter_subset_left isClosed_closure
  have hc:IsCompact (closure (mound f p)):=isCompact_Icc.of_isClosed_subset isClosed_closure (hS.trans hw)
  obtain ⟨w,hW,_⟩:=raises hu hs (start h) hn
  obtain ⟨w,hW,hm⟩:=hc.exists_isMaxOn ⟨w,subset_closure hW⟩ continuous_snd.continuousOn
  obtain ⟨hz,hG⟩:=closed_mound hu h.1.1.angle hs hn hW
  obtain ⟨v,hv,he⟩:=expands hu hs h.1.1.angle hG hz (hw hz).2.1
  obtain ⟨u,hU,hV⟩:=raises hu hs hv hn
  exact (he.trans_le hV).not_ge (hm (subset_closure hU))
end Wool
end Arch

end Chambers.Ascend.Dune
