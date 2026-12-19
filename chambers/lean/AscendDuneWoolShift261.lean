import AscendDuneWoolHill261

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

def valid (p:Params) (k:ℝ) (z:Plane):=Good (map p k z)∧Ascend.score (map p k z)<0
theorem valid_near (h:Sun p) (ht:p.θ<0) (hz:z∈carpet p) (hv:valid p k z):
    ∀ᶠw in 𝓝 z,valid p k w:=by
  have hh:Good (param (codeP (map p k z))):=by simpa using hv.1
  filter_upwards [(smooth (k:=k) h ht hz).2.2.1.eventually hh.near,
    (grade_reg h ht hz hv.1.pos).eventually_mem (Iio_mem_nhds hv.2)] with w hw hs
  exact ⟨by simpa using hw,hs⟩
theorem leftward (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈plain f p k)
    (hs:s≤z.2) (hv:∀x∈Icc s z.2,valid p k (z.1,x)):(z.1,s)∈plain f p k:=by
  obtain ⟨hu,hh⟩:=sky_ok h ht hz.1.1
  have hX:=half_ok hu hz.1.1.1
  have hA:0<s:=(hv _ ⟨le_rfl,hs⟩).1.pos
  refine ⟨⟨hz.1.1,hA.le,hs.trans hz.1.2.2⟩,hz.2.1,?_⟩
  apply toward (v:=factor (sky p z.1) k) hu hh hz.2.1 (hz.1.2.2.trans_lt hX.1) hs hz.2.2
  intro x hx
  have ha:=hA.trans_le hx.1
  have hT:=hx.2.trans hz.1.2.2
  obtain ⟨hG,hS⟩:=hv _ hx
  have hd:squeeze (map p k (z.1,x))<0:=div_neg_of_neg_of_pos hS (mul_pos ha (add_pos zero_lt_one ha))
  exact ⟨hG,weightD hu hh ⟨ha,hT.trans_lt hX.2⟩,(neg_pos.mpr hd).le,fun _=>le_rfl,
    .inr (paid.quiet h ht hk (z:=(z.1,x)) ⟨hz.1.1,ha.le,hT⟩ ha)⟩
theorem below (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈closure (plain f p k))
    (hv:valid p k z):∃a<z.2,∀x∈Icc a z.2,Runs f (map p k (z.1,x)):=by
  have hA:=plain_sub hz
  obtain ⟨S,hS,T,hT,hsub⟩:=mem_nhds_prod_iff.mp (valid_near h ht hA hv)
  obtain ⟨l,r,hI,hV⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨a,ha,ha'⟩:=exists_between hI.1
  refine ⟨a,ha',fun x hx=>?_⟩
  have hg:valid p k (z.1,x):=hsub ⟨mem_of_mem_nhds hS,hV ⟨ha.trans_le hx.1,hx.2.trans_lt hI.2⟩⟩
  apply limit_runs h ht hk _ hg.1
  rcases hx.2.eq_or_lt with rfl|he
  · exact hz
  obtain ⟨u,hu,hh⟩:=mem_closure_iff_seq_limit.mp hz
  apply mem_closure_of_tendsto (hh.fst_nhds.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hh.fst_nhds.eventually hS,hh.snd_nhds.eventually (Ioo_mem_nhds he hI.2)] with n hS hI
  exact leftward h ht hk (hu n) hI.1.le (fun y hy=>hsub ⟨hS,hV ⟨(ha.trans_le hx.1).trans_le hy.1,hy.2.trans_lt hI.2⟩⟩)
theorem shift (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈closure (plain f p k))
    (hv:valid p k z) (hq:1/3<z.1):∃w∈plain f p k,w.1=z.1:=by
  have hA:=plain_sub hz
  obtain ⟨hu,hh⟩:=sky_ok h ht hA.1
  obtain ⟨a,ha,hr⟩:=below h ht hk hz hv
  let g:=rev (link (sky p z.1) k)
  have he (t:ℝ):g (-t)=map p k (z.1,t):=by simp [g,rev,map]
  have hR:Runs f (g (-a)):=by rw [he];exact hr _ ⟨le_rfl,ha.le⟩
  have hX:0<a:=(hr _ ⟨le_rfl,ha.le⟩).1.pos
  have hI:a∈Ioo 0 (port (sky p z.1)):=⟨hX,(ha.trans_le hA.2.2).trans (half_ok hu hq.le).2⟩
  have hs:0≤ -squeeze (g (-a)):=neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hR.2.le
    (mul_pos hR.1.pos (add_pos zero_lt_one hR.1.pos)).le)
  have hl:=move hu hI (weightD (k:=k) hu hh hI)
  have ht:Track g (-boost (g (-a)) (-squeeze (g (-a)))) (shapeD (sky p z.1) a) (-a):=by
    apply reverse_track (g:=link (sky p z.1) k)
    rw [neg_neg,he];exact hl.track
  have hn:NoUpper (g (-a)):=by
    intro r hT
    apply falling_before ⟨hR.1,hR.2,hT⟩ ht hs le_rfl (neg_lt_neg ha)
    intro y hy
    exact hr (-y) ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hB:Bud f (g (-a)):=⟨hR,hR.1.blank ⟨hR.2,hn⟩⟩
  exact ⟨(z.1,a),⟨⟨hA.1,hX.le,ha.le.trans hA.2.2⟩,hq,he a ▸ hB⟩,rfl⟩
end Wool
end Arch

end Chambers.Ascend.Dune
