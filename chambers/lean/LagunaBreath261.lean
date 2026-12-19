import LagunaReturn261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open Sheet (Steps out cout)
variable {a:Sheet}
def Window (f:Coeff) (y:ℝ):=0<y ∧ ∀z∈Ioc 0 y,Ready (f,z)
theorem tiny (h:a.Plateau):∃r>0,∀ᶠ g in 𝓝 (a.F 0),vel g 0=0→Window g r:=by
  have hp:=Hopf.zeroTrace (a.mark 0).2.1 (h.pos.trans_eq (a.mark 0).2.2.symm)
  obtain ⟨H⟩:=hp.sectionFlow
  obtain ⟨R,hR,hg⟩:=FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H hp)
  have hc:Continuous (fun f:Coeff=> (FourCycles.Flow.coefficients (field f),(0:Plane))):=
    continuous_fst.comp (smooth.continuous.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ)))))
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [(hc.tendsto _).eventually hg] with f hh he
  refine ⟨half_pos hR,?_⟩
  intro z hz
  simp only [FourCycles.Flow.field_coefficients] at hh
  exact hh z ((abs_of_pos hz.1).trans_lt (hz.2.trans_lt (half_lt_self hR))) ((field_eval _ _).trans he) hz.1
theorem Window.near (h:Window (a.F 0) x) (hp:a.Plateau):
    ∀ᶠ g in 𝓝 (a.F 0),vel g 0=0→Window g x:=by
  obtain ⟨r,hr,hg⟩:=tiny hp
  have hv:∀ᶠ g in 𝓝 (a.F 0),∀z∈Icc r x,Ready (g,z):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz;exact (regular (h.2 _ ⟨hr.trans_le hz.1,hz.2⟩) (a.mark _).1).2
  filter_upwards [hg,hv] with g hg hv he
  refine ⟨h.1,?_⟩
  intro z hz
  rcases le_total z r with h'|h'
  · exact (hg he).2 _ ⟨hz.1,h'⟩
  exact hv _ ⟨h',hz.2⟩
theorem Window.expands (h:a.Plateau) (hr:x=0 ∨ Root (a.F 0) x):∃z>x,Window (a.F 0) z:=by
  rcases hr with rfl|hr
  · obtain ⟨r,hp,hg⟩:=tiny h;exact ⟨r,hp,hg.self_of_nhds (a.mark _).1⟩
  have hv:Continuous (fun y:ℝ=>(a.F 0,y)):=continuous_const.prodMk continuous_id
  obtain ⟨y,hy,hb⟩:=(nhdsGT_basis x).eventually_iff.mp
    (((hv.tendsto x).eventually (regular hr.1 (a.mark _).1).2).filter_mono nhdsWithin_le_nhds)
  obtain ⟨z,hz,hz'⟩:=exists_between hy
  refine ⟨z,hz,hr.radius.trans hz,?_⟩
  intro s hs
  rcases le_or_gt s x with ht|ht
  · exact hr.shelf (by linarith only [h.pos]) _ ⟨hs.1,ht⟩
  exact hb ⟨ht,hs.2.trans_lt hz'⟩
def Breath (f:Coeff):=∃z,Window f z ∧ D (f,z)<0
theorem breath (h:a.Plateau) (hs:(a,0)∈closure {v|Solo v}):Breath (a.F 0):=by
  obtain ⟨l,hl,hm⟩:=closure_filter hs
  have hf:Tendsto out l (𝓝 (a.F 0)):=(cout.tendsto _).mono_left hl
  change ∀ᶠ v in (l:Filter Steps),∃x,Down (out v) x ∧ ∀y,x<y → (∀z∈Icc x y,Ready (out v,z)) → D (out v,y)≤0 at hm
  obtain ⟨r,hr⟩:=hm.choice
  obtain ⟨x,hx,ht⟩:=closes h le_rfl (by linarith only [h.pos]) hf (hr.mono fun _ h=>⟨h.1.1.radius, h.1.stays⟩)
  have hp:0≤x:=ge_of_tendsto ht (hr.mono fun _ h=>h.1.1.radius.le)
  obtain ⟨y,hy,hv⟩:=Window.expands h hx
  obtain ⟨z,hz,he⟩:=nonflat h hy (fun _ h=>hv.2 _ ⟨hp.trans_lt h.1,h.2.le⟩)
  have hw:Window (a.F 0) z:=⟨hp.trans_lt hz.1,fun _ h=>hv.2 _ ⟨h.1,h.2.trans hz.2.le⟩⟩
  have hc:ContinuousAt (fun g:Coeff=> D (g,z)) (a.F 0):=
    (regular (hw.2 z ⟨hw.1,le_rfl⟩) (a.mark _).1).1.continuousAt.comp (f:=fun g:Coeff=>(g,z)) (x:=a.F 0) (continuousAt_id.prodMk continuousAt_const)
  refine ⟨z,hw,lt_of_le_of_ne ?_ he⟩
  apply le_of_tendsto (hc.tendsto.comp hf)
  filter_upwards [hr,ht.eventually (Iio_mem_nhds hz.1),hf.eventually (hw.near h)] with v hr ht hw
  exact hr.2 _ ht (fun _ h=>(hw (v.1.mark _).1).2 _ ⟨hr.1.1.radius.trans_le h.1,h.2⟩)
end Hit
end Chambers.Sct.Inlet
