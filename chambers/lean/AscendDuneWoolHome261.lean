import AscendDuneWoolShift261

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

theorem escape (h:Sun p) (ht:p.θ<0) (hz:z∈plain f p k):∃w∈plain f p k,w.1<z.1:=by
  have hv:=hz.2.2
  have ha:0<z.2:=hv.1.1.pos
  have he:∀ᶠw in 𝓝 z,Bud f (map p k w):=by
    filter_upwards [(smooth (k:=k) h ht hz.1).2.2.1.eventually hv.near,
      (grade_reg h ht hz.1 ha).eventually_mem (Iio_mem_nhds hv.1.2)] with w hw hh
    rw [Shelf.recover] at hw
    exact hw (by simp [map,link,thread,chart]) hh
  have hc:ContinuousAt (fun x:ℝ=>(x,z.2)) z.1:=by fun_prop
  obtain ⟨t,hI,hT⟩:=((show ∀ᶠt in 𝓝[<] z.1,t∈Ioo (1/3) z.1 from Ioo_mem_nhdsLT hz.2.1).and
    ((hc.eventually he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨(t,z.2),⟨⟨⟨hI.1.le,hI.2.le.trans hz.1.1.2⟩,hz.1.2⟩,hI.1,hT⟩,hI.2⟩
theorem land (h:Bud f p) (hs:Side p):Balance.Home false f:=by
  have hp:=h.1.1
  obtain ⟨k,hk,w,hw⟩:=enter h hs
  obtain ⟨w,hw,_⟩:=ending hp.toSun hp.angle hk hw
  have hK:IsCompact (closure (crest f p k)):=
    (carpet_compact p).of_isClosed_subset isClosed_closure (crest_sub.trans plain_sub)
  obtain ⟨z,hz,hm⟩:=hK.exists_isMinOn ⟨w,subset_closure hw⟩ continuous_fst.continuousOn
  have hA:=summit hp.toSun hp.angle hk hz
  have hR:=limit_runs hp.toSun hp.angle hk (crest_sub hz) hA
  rcases le_or_gt z.1 (1/3) with hq|hq
  · exact low hR.1 hq
  obtain ⟨u,hu,hu'⟩:=shift hp.toSun hp.angle hk (crest_sub hz) ⟨hA,hR.2⟩ hq
  obtain ⟨a,ha,ha'⟩:=escape hp.toSun hp.angle hu
  obtain ⟨b,hb,hb'⟩:=ending hp.toSun hp.angle hk ha
  exact ((hb'.trans_lt (ha'.trans_eq hu')).not_ge (hm (subset_closure hb))).elim
theorem Bud.home (h:Bud f p):Balance.Home false f:=by
  rcases le_or_gt p.q (1/3) with hq|hq
  · exact low h.1.1 hq
  rcases le_or_gt (largeRadius p) p.A with hr|hr
  · exact boundary h.1.1 hq hr h.1.2
  exact land h ⟨hq,hr⟩
end Wool
theorem empty_home (h:Near f p) (hb:Blank p):Balance.Home false f:=Wool.Bud.home ⟨⟨h,hb.1⟩,h.blank hb⟩
end Arch

end Chambers.Ascend.Dune
