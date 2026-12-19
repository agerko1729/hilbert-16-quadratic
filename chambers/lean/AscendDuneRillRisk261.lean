import AscendDuneRillFrame261
import AscendDuneRillDanger261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {u:Base} {i:Plane} {B:ℝ}
def stop (p:Params):=(1+p.q)/p.k
def zone (p:Params):=uIcc p.A (stop p)
theorem start_zone (p:Params):p.A∈zone p:=left_mem_uIcc
theorem zone_pos (h:Sun p) (hy:y∈zone p):0<y:=
  (lt_min h.pos (div_pos (add_pos zero_lt_one h.left) h.k_pos)).trans_le hy.1
def plate (c:Params) (a:ℝ):=body c (a,0,0)
def risk (c:Params):Set Plane:={z|z.1∈zone c ∧ Danger (plate c z.1) z.2}
theorem risk_compact (c:Params):IsCompact (risk c):=by
  have hC:Continuous (fun z:Plane=>Pi (plate c z.1) z.2):=by
    unfold Pi L plate body frame Shelf.form Params.t;dsimp;fun_prop
  have hg:IsClosed (risk c):=
    (isClosed_Icc.preimage continuous_fst).inter
      (((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_fst)).inter
        (isClosed_le (by fun_prop : Continuous (fun z:Plane=>z.2^2*c.θ/2)) hC))
  apply ((isCompact_Icc (a:=min c.A (stop c)) (b:=max c.A (stop c))).prod
    (isCompact_Icc (a:=(-1:ℝ)) (b:=max c.A (stop c)))).of_isClosed_subset hg
  rintro z ⟨hu,⟨hv,hh⟩,_⟩
  exact ⟨hu,hv,hh.trans hu.2⟩
def cost (p:Params) (y:ℝ):=(p.k*(1+p.A)-y)/(2*y^2*(1+y))
theorem parameters (h:Sun p) (ht:0<p.θ):
    ∃B N δ:ℝ,total p<B∧0<δ∧0<N∧∀k∈Ioo 0 δ,∀u:Base,u.1∈zone p→Rule (body p u) (k,N) B:=by
  let F:=fun z:Plane=>max (P (plate p z.1) z.2) (cost (plate p z.1) z.2)
  have hF:ContinuousOn F (risk p):=by
    intro z hz
    have hu:Sun (plate p z.1):=sun h (zone_pos h hz.1)
    obtain ⟨hr,hn,_⟩:=hz.2.range hu ht
    have he:0<1+z.2:=by linarith only [hr]
    apply ContinuousAt.continuousWithinAt
    unfold F P cost Rock.L plate body frame Shelf.form Params.t Params.k;dsimp
    fun_prop (disch:=positivity)
  obtain ⟨M,hM⟩:=((risk_compact p).image_of_continuousOn hF).bddAbove
  let d:=min p.A (stop p)
  have hd:0<d:=lt_min h.pos (div_pos (add_pos zero_lt_one h.left) h.k_pos)
  let δ:=min 1 (min (p.θ/2) (d*p.θ))
  let B:=max (max M 0) (total p)+1
  have hB:M+1≤B:=add_le_add_left ((le_max_left M 0).trans (le_max_left ..)) 1
  have hp:total p<B:=(le_max_right ..).trans_lt (lt_add_one _)
  have hh:0<B:=by unfold B;positivity
  refine ⟨B,B,δ,hp,by unfold δ;positivity,hh,?_⟩
  intro k hk u hu
  have hb:k<1∧k<p.θ/2∧k<d*p.θ:=by simpa only [δ,lt_min_iff] using hk.2
  have hw y (hy:Danger (body p u) y):P (body p u) y≤M∧cost (body p u) y≤M:=by
    have he:(u.1,y)∈risk p:=⟨hu,hy⟩
    exact max_le_iff.mp (hM (mem_image_of_mem _ he))
  refine ⟨hk.1,hh.le,hb.2.1,hb.2.2.trans_le (mul_le_mul_of_nonneg_right hu.1 ht.le),
     fun y hy=>(add_lt_add_of_le_of_lt (hw _ hy).1 hb.1).trans_le hB,?_⟩
  intro y hy
  obtain ⟨hl,hn,_⟩:=hy.range (sun h (zone_pos h hu)) ht
  have hk:0<1+y:=by linarith only [hl]
  have hv:=((hw y hy).2.trans_lt (lt_add_one M)).trans_le hB
  have he:0<2*y^2*(1+y):=by positivity
  linarith only [(div_lt_iff₀ he).mp hv]

end Stream.Rill
end Chambers.Ascend.Dune
