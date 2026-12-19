import ZgladeProbe261
import AscendDuneGladePress261
import AscendDuneArchPeak261
import AscendDuneArchQuiet261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

open Arch.Sap
open Fence.Port (Pair)

theorem Summit.rest (h:Summit p):Rest p:=h.toGood.rest h.pole
theorem Summit.tail (h:Summit p):p.k<p.q*p.A:=gate h.rest h.angle h.fair
theorem Summit.polar (h:Summit p):Pole p:=⟨h.toGood,h.pole,h.angle⟩

theorem Pole.sky (h:Pole p) (hz:Touch 2 true f (codeP p)):Top p:=by
  have ha:=Channel.weak_back h.toGood h.angle.le h.zero
  simpa only [Shelf.recover] using Channel.shelter (by simpa using h.toGood) (by simpa using ha) hz

theorem Summit.tiny (h:Summit p) (hr:0<r):
    ∀ᶠw in 𝓝 (codeP p),∀m x,Edge (param w) m x→x<r:=by
  by_contra! hn
  have he:∃ᶠw in 𝓝 (codeP p),∃m x,Edge (param w) m x∧pt (param w) x∈Prod.snd ⁻¹' Ici r:=hn
  obtain ⟨m,x,k,hx,hr'⟩:=tight h.toSun h.angle he
  rw [((isClosed_Ici.preimage continuous_snd).closure_eq)] at hr'
  rcases hx with ⟨rfl,_⟩|hx
  · exact hr.not_ge hr'
  rw [(k.joined h.pole).1] at hx
  exact h.empty _ hx

structure Pond (p:Params) (m:Plane) (r:ℝ) : Prop extends Good p where
  angle:p.θ<0
  up:0<m.2
  good:m∈p.field.good
  stem:Duets.Stem p m r
  endneg:Δ p m r<0

namespace Pond
variable (h:Pond p m r)
include h
theorem zero:p.field.eval m=0:=h.good.1

theorem hot (hr:0<r) (ht:0<p.field.trace m):∃x,Cross p m x:=by
  obtain ⟨v,hv,hS⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 r from Ioo_mem_nhdsGT hr).and
    ((source_sign h.good ht).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc' hv.2.le (Duets.span_cont h.zero (h.stem.part hv.1))
    ⟨h.endneg.le,(hS (h.stem _ (Ioo_subset_Ioc_self hv))).le⟩
  exact ⟨z,h.zero,h.up,h.stem _ ⟨hv.1.trans_le hz.1,hz.2⟩,sub_eq_zero.mp he⟩

theorem pair (ht:p.field.trace m<0) (hx:x∈Ioo 0 r) (hc:0<Δ p m x):Nonempty (Pair p m):=by
  obtain ⟨v,hv,hS⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    ((sink_sign (show p.field.attractingFocus m from ⟨h.good,ht⟩)).filter_mono nhdsWithin_le_nhds)).exists
  have hu:=Duets.span_cont h.zero (h.stem.part hv.1)
  obtain ⟨a,ha,he⟩:=intermediate_value_Icc hv.2.le (hu.mono (Icc_subset_Icc_right hx.2.le))
    ⟨(hS (h.stem _ ⟨hv.1,(hv.2.trans hx.2).le⟩)).le,hc.le⟩
  obtain ⟨b,hb,hf⟩:=intermediate_value_Icc' hx.2.le (Duets.span_cont h.zero (h.stem.part hx.1))
    ⟨h.endneg.le,hc.le⟩
  refine ⟨⟨a,b,⟨h.zero,h.up,h.stem _ ⟨hv.1.trans_le ha.1,ha.2.trans hx.2.le⟩,sub_eq_zero.mp he⟩,
    ⟨h.zero,h.up,h.stem _ ⟨hx.1.trans_le hb.1,hb.2⟩,sub_eq_zero.mp hf⟩,?_⟩⟩
  exact (ha.2.lt_of_ne (fun e=>hc.ne' (e ▸ he))).trans_le hb.1

theorem rig (ht:p.field.trace m<0) (a:Pair p m) (hs:¬circuit (model p)) (hu:Top p):Rig 2 true p:=by
  obtain ⟨_,hh⟩:=rail h.toGood h.angle ht a.left
  obtain ⟨hl,hr,he⟩:=rigid hh ht a
  have hd:Hard p m:=by
    intro x hx
    rcases he _ hx with rfl|rfl
    · exact hl.ne'
    exact hr.ne
  have hv:hits p.field m={a.lo,a.hi}:=by
    ext x;rw [mem_insert_iff,mem_singleton_iff]
    refine ⟨fun hx=>he _ ⟨h.zero,h.up,hx.1,sub_eq_zero.mp hx.2⟩,?_⟩
    rintro (rfl|rfl)
    · exact ⟨a.left.ray,sub_eq_zero.mpr a.left.fix⟩
    exact ⟨a.right.ray,sub_eq_zero.mpr a.right.fix⟩
  have hU:=h.toGood.regular h.up h.zero ht.ne hs hd hu.lower
  obtain ⟨z,hz,he⟩:=h.rear
  refine ⟨m,z,⟨h.toSun,hU,h.pure,h.up,h.zero,hz,he,?_⟩,ht,h.toGood.back he hz⟩
  unfold sizes
  rw [model_field,hu.only h.toGood h.up h.zero,le_antisymm (nest_hits p m) (hit_count h.good (horiz p) ht.ne),hv,encard_pair a.lt.ne]
  rfl
end Pond

end Chambers.Ascend.Dune.Glade
