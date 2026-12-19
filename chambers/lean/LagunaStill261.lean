import LagunaCoal261
import InletStays261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
variable {ι:Type*} {l:Ultrafilter ι} {F:ι→Coeff} {r:ι→ℝ}
theorem closes (h:a.Plateau) (ht:0≤t) (hw:t^2≤4*a.Δ)
    (hf:Tendsto F l (𝓝 (a.F t))) (hp:∀ᶠ i in (l:Filter ι),0<r i ∧ Limit.AffineLocal.Stays (F i) Sheet.Upper (peg (r i))):
    ∃ x,(x=0 ∨ Root (a.F t) x) ∧ Tendsto r l (𝓝 x):=by
  obtain ⟨m,hm,hG⟩:=Limit.AffineLocal.held Sheet.upper_closed hf (h.upper t) (h.neg_upper t)
    (h.range t).sector.infty.1 (h.expands ht) (hp.mono fun _ hh=>hh.2)
  have hr:Tendsto r l (𝓝 m.1):=hm.fst_nhds
  have he:peg m.1=m:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hm.snd_nhds)
  rcases hG with ⟨heq,htr⟩|⟨G,hG,hi⟩
  · have hz:m.1=0:=by rw [←he] at heq;simpa [Sheet.F,vel,hom,peg] using congrArg Prod.snd heq
    exact ⟨_,.inl hz,hr⟩
  have hx:0≤m.1:=ge_of_tendsto hr (hp.mono fun _ ht=>ht.1.le)
  have hx':0<m.1:=by
    rcases hx.eq_or_lt with hx|hx
    swap;exact hx
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=hG
    obtain ⟨u,hu⟩:=hi
    have hv:=(show FourCycles.Loop _ from ⟨z,hz,hn,T,hT,hper⟩).regular u
    exfalso;apply hv
    change (field (a.F t)).eval (z u)=0
    rw [hu,←he,←hx,field_eval];exact (a.mark _).1
  exact ⟨_,.inr (periodic hw hx' hG (he.symm ▸ hi)).1,hr⟩
def Flat (f:Coeff)(x:ℝ):=∀ᶠ y in 𝓝 x,Root f y
theorem Flat.down (h:Flat f x):Down f x:=by
  have he:FourCycles.Confinement.delta (field f) 0=ᶠ[𝓝 x] (fun _=>0):=h.mono fun _ h=>h.2
  exact ⟨h.self_of_nhds,by rw [he.deriv_eq,deriv_const]⟩
theorem Root.flat (h:Root f x) (he:vel f 0=0) (hf:∃ᶠ y in 𝓝 x,Flat f y):Flat f x:=by
  obtain ⟨ha,hb⟩:=regular h.1 he
  have hc:AnalyticAt ℝ (fun y:ℝ=>(f,y)) x:=analyticAt_const.prod analyticAt_id
  rcases (ha.comp hc).eventually_eq_zero_or_eventually_ne_zero with hd|hd
  · exact (hc.continuousAt.eventually hb).and hd
  have hh:=eventually_nhdsWithin_iff.mp hd
  obtain ⟨y,hy,hh⟩:=(hf.and_eventually (eventually_eventually_nhds.mpr hh)).exists
  by_cases hn:y=x
  · rwa [hn] at hy
  exact (hh.self_of_nhds hn hy.self_of_nhds.2).elim
theorem level_compact (h:a.Plateau) (hx:0<x):IsCompact {z | x≤z ∧ Flat (a.F 0) z}:=by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro l hl
  change ∀ᶠ z in (l:Filter ℝ),x≤z ∧ Flat (a.F 0) z at hl
  have hp:∀ᶠ z in (l:Filter ℝ),0<z ∧ Limit.AffineLocal.Stays (a.F 0) Sheet.Upper (peg z):=
    hl.mono fun _ hz=>⟨hx.trans_le hz.1,hz.2.down.stays⟩
  obtain ⟨r,hr,hR⟩:=closes h le_rfl (by linarith only [h.pos]) tendsto_const_nhds hp
  have hh:x≤r:=ge_of_tendsto hR (hl.mono fun _ he=>he.1)
  have hg:=hr.resolve_left (hx.trans_le hh).ne'
  exact ⟨r,⟨hh,hg.flat (a.mark 0).1 (hR.frequently (hl.mono fun _ he=>he.2).frequently)⟩,tendsto_id'.mp hR⟩
theorem noFlat (h:a.Plateau) (hf:Flat (a.F 0) x):False:=by
  obtain ⟨r,hr,hm⟩:=(level_compact h hf.self_of_nhds.radius).exists_isMaxOn ⟨x,le_rfl,hf⟩ continuous_id.continuousOn
  have hp:∀ᶠ z in 𝓝 r,Flat (a.F 0) z:=eventually_eventually_nhds.mpr hr.2
  obtain ⟨z,hz,hh⟩:=((show ∀ᶠ z in 𝓝[>] r,r<z from self_mem_nhdsWithin).and (hp.filter_mono nhdsWithin_le_nhds)).exists
  exact hz.not_ge (hm ⟨hr.1.trans hz.le,hh⟩)
theorem nonflat (h:a.Plateau) (hx:x<y) (hh:∀z∈Ioo x y,Ready (a.F 0,z)):∃z∈Ioo x y,D (a.F 0,z)≠0:=by
  by_contra! hn
  obtain ⟨z,hz,hz'⟩:=exists_between hx
  exact noFlat h (show Flat (a.F 0) z from (isOpen_Ioo.eventually_mem ⟨hz,hz'⟩).mono fun _ h=>⟨hh _ h,hn _ h⟩)
end Hit
end Chambers.Sct.Inlet
