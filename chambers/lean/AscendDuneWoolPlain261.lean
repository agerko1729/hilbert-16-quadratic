import AscendDuneWoolStrip261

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

def plain (f:Coeff) (p:Params) (k:ℝ):Set Plane:=carpet p ∩ {w|1/3<w.1 ∧ Bud f (map p k w)}
def crest (f:Coeff) (p:Params) (k:ℝ):Set Plane:=closure (plain f p k) ∩
  {w|w.2=1/2 ∨ codeP (map p k w)∈Fringe f}
theorem plain_sub:closure (plain f p k)⊆carpet p:=closure_minimal inter_subset_left (carpet_compact p).isClosed
theorem crest_sub:closure (crest f p k)⊆closure (plain f p k):=closure_minimal inter_subset_left isClosed_closure
theorem paid.quiet (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈carpet p) (he:0<z.2):Quiet (map p k z):=by
  have hd: (map p k z).β=weight (sky p z.1) k z.2:=(zeros (sky_ok h ht hz.1).1 he).2
  rw [Quiet,hd];exact hk z hz
theorem ending (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈plain f p k):∃w∈crest f p k,w.1=z.1:=by
  obtain ⟨hu,hh⟩:=sky_ok h ht hz.1.1
  obtain ⟨hA,hq,hB⟩:=hz
  have hs:0<z.2:=hB.1.1.pos
  rcases forward hu hh hq hs hA.2.2 (fun x hx=>hk (z.1,x) ⟨hA.1,hs.le.trans hx.1,hx.2⟩) hB with hW|⟨x,hX,hG,r,hr⟩
  · refine ⟨(z.1,1/2),⟨subset_closure ⟨⟨hA.1,by norm_num,le_rfl⟩,hq,hW⟩,.inl rfl⟩,rfl⟩
  have he:Continuous (fun y:ℝ=>(z.1,y)):=by fun_prop
  refine ⟨(z.1,x),⟨?_,.inr ?_⟩,rfl⟩
  · apply mem_closure_of_tendsto ((he.tendsto x).mono_left (nhdsWithin_le_nhds (s:=Iio x)))
    filter_upwards [Ioo_mem_nhdsLT hX.1] with y hy
    exact ⟨⟨hA.1,(hs.trans hy.1).le,hy.2.le.trans hX.2⟩,hq,hG _ (Ioo_subset_Ico_self hy)⟩
  change 1/3<(param (codeP (map p k (z.1,x)))).q ∧ _
  simp only [Shelf.recover]
  exact ⟨hq,hX.2.trans_lt (half_ok hu hq.le).1,r,hr⟩
theorem summit (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈closure (crest f p k)):
    Good (map p k z):=by
  have hs:=plain_sub (crest_sub hz)
  obtain ⟨hu,hθ⟩:=sky_ok h ht hs.1
  have hX:=half_ok hu hs.1.1
  by_cases he:z.2=1/2
  · exact wide_open hu hs.1.1 hθ he.ge (hs.2.2.trans hX.2.le) ((mul_pos (by norm_num) (neg_pos.mpr hθ)).trans_le (hk z hs))
  obtain ⟨y,hy,hY⟩:=mem_closure_iff_seq_limit.mp hz
  have hg:codeP (map p k z)∈closure (Fringe f):=by
    apply mem_closure_of_tendsto ((smooth (k:=k) h ht hs).2.2.1.tendsto.comp hY)
    filter_upwards [hY.snd_nhds.eventually_ne he] with n hn
    exact (hy n).2.resolve_left hn
  have hw:0<z.2:=held hg hu.left
  have hT:Sun (map p k z):=sun hu hw
  have hθ:(map p k z).θ<0:=hθ
  have hP:(map p k z).A≤port (map p k z):=hs.2.2.trans hX.2.le
  simpa using fringe_good hg (by simpa) (by simpa) (by simpa)

theorem at_origin (h:Sun p):map p (fee (sky p p.q) x y) (p.q,x)=point p x y:=by
  unfold map link thread
  rw [fee_eq]
  unfold point chart
  rw [sky_same h];rfl
theorem enter (h:Bud f p) (hs:Side p):∃k,paid p k∧(plain f p k).Nonempty:=by
  have hu:=h.1.1
  obtain ⟨H,hH⟩:=cover hu.toSun hu.angle hs.1.le
  obtain ⟨z,hz,hZ⟩:=high h hs H
  obtain ⟨v,hv,hV,ha,hB⟩:=short_bud hz.2 ⟨hs.1,hz.1.trans_lt hs.2⟩
  have he:(Field p z).β=z.2:=(zeros hu.toSun (a:=z.1) hz.2.1.1.pos).2
  rw [he] at ha
  refine ⟨_,hH _ ⟨hv.le,hV⟩ _ (hZ.trans ha),(p.q,v.1),⟨⟨hs.1.le,le_rfl⟩,hv.le,hV⟩,hs.1,?_⟩
  rw [at_origin hu.toSun]
  exact hB
end Wool
end Arch

end Chambers.Ascend.Dune
