import AscendDunePondGrade261
import AscendDunePondIsle261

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

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

open FourCycles.Confinement (Signed)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable (s:Graph (DN (a.gap H)) (stem p))

variable {s}
def A (u:Row):=u.1.2.1
theorem regA:Continuous A:=continuous_fst.snd.fst
theorem reg_room:Continuous (fun u:Row=>room (param u.1) (A u)):=by
  unfold Shelf.room Params.k Shelf.form A;dsimp;fun_prop
def readL (p:Params) (u:Row):=(pane u,A u-p.A)
theorem readL_reg (h:Up p):Tendsto (readL p) (𝓝 (pt p 0)) (𝓝 (markL p,0)):=by
  have hr:ContinuousAt (readL p) (pt p 0):=(pane_core h).prodMk (regA.continuousAt.sub continuousAt_const)
  have hv:readL p (pt p 0)=(markL p,0):=by rw [readL,pane_pt];simp [pt,A,Shelf.code]
  rw [←hv];exact hr
theorem identifies (w:Up p) (z:Up c) (he:markL p=markL c) (ha:p.A=c.A):p=c:=by
  have hr:stem p=stem c:=by rw [←fieldKey_eq p,←fieldKey_eq c,he,ha]
  have ht:codeP p=codeP c:=by rw [←Knit.put_stem w.toRest,←Knit.put_stem z.toRest,hr]
  simpa using congrArg param ht
theorem chart (h:Up p):∃g:Base→ℝ,∀ᶠu in 𝓝 (pt p 0),Up (param u.1)→g (pane u)=A u:=by
  obtain ⟨g,_,_,_,hh⟩:=Loom.solve (gauge_reg h) (slope h).ne'
  refine ⟨fun v=>g v+p.A,?_⟩
  filter_upwards [(readL_reg h).eventually hh] with u hv he
  have h₀:gauge p (readL p u)=gauge p (markL p,0):=(grade_eq p (param u.1)).trans (he.grade.trans (gauge_zero h).symm)
  change g (pane u)+p.A=A u
  rw [show g (pane u)=A u-p.A from hv h₀,sub_add_cancel]
theorem above (h:Up p):∀ᶠu in 𝓝 (pt p 0),u∈levelS p→p.A≤A u→0≤Shelf.grade (param u.1):=by
  have hv:∀ᶠt in 𝓝 (0:ℝ),0≤t→0≤gauge p (markL p,t):=by
    filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (slope h) (gauge_zero h)] with t ht hr
    rcases hr.eq_or_lt with rfl|he
    · exact (gauge_zero h).ge
    exact (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr he)))).le
  filter_upwards [(readL_reg h).snd_nhds.eventually hv] with u hu he hh
  rw [←grade_eq p (param u.1),show markL (param u.1)=markL p from he]
  exact hu (sub_nonneg.mpr hh)
theorem pin (h:Up p) (s:Graph (DN (a.gap H)) (stem p)):
    ∀ᶠu in 𝓝 (pt p 0),u∈levelS p→p.A≤A u→u∈closure (land f)→u=pt p 0:=by
  obtain ⟨c⟩:=FlatSheet.exists_mark h.focus h.side
  obtain ⟨E⟩:=(FlatSheet.focus_trace h.focus).sectionFlow
  have ht:Tendsto (fun u:Row=>(u.2,bp (param u.1))) (𝓝 (pt p 0)) (𝓝 (loc p 0)):=by
    have hc:=((base_cont (w:=codeP p) h.left).tendsto.comp (continuousAt_fst (p:=pt p 0)).tendsto)
    simpa [pt,loc,Function.comp_def] using ((continuousAt_snd (p:=pt p 0)).tendsto.prodMk_nhds hc)
  obtain ⟨g,hg⟩:=chart h
  have h₀:g (markL p)=p.A:=by rw [←pane_pt p 0];exact hg.self_of_nhds (by simpa [pt] using h)
  filter_upwards [hg,above h,ht.eventually (isles c E h),(domain s h).eventually_nhds] with u hv hh hk hd he ha hu
  have hz:=Domain.cluster hd hu
  have hd:=hd.self_of_nhds
  have hb:bud f (param u.1) u.2:=by rwa [bud,point]
  rcases hb.radius.eq_or_lt with hr|hr
  · have w:=hd.zero hz hr.symm
    have hs:p.A=A u:=h₀.symm.trans ((congrArg g he.symm).trans (hv w))
    have hp:=identifies w h he hs.symm
    rw [←point u,hp,←hr]
  have hj:=hd.strong hz hr hu
  have hq:u.1.1=(p.q,p.C):=congrArg (fun v:Base=>(v.1,v.2.1)) he
  have hF:=fixed_fit hq
  have hX:Cross (fit p (bp (param u.1))) _ u.2:=hF.symm ▸ hj.edge
  have hH:0≤Ascend.height p (bp (param u.1)):=by
    change 0≤Ascend.height (fit p (bp (param u.1))) (bp (param u.1))
    rw [hF,←height_eq hd.good.range]
    exact Course.height_nn hd.good.toSun hb.touch
  have hv:Shelf.grade (fit p (bp (param u.1)))<0:=hk.clear hr hH (hk.hit hX)
  rw [hF] at hv;exact (hv.not_ge (hh he ha)).elim
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
