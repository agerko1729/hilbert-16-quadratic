import AscendEachGrid261

/-! Every chart chamber meeting a central matched pair
    is in the same coefficient-space component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
variable {x y : U} {p : Params} {u v : Base} {t : ℝ}

def Balanced (x : U) := ∃p,Interior x p ∧ Central p ∧ slack p=0

theorem Balanced.flip (h : Balanced x) : Balanced (mirrorX x) := by
  obtain ⟨p,hp,hc,he⟩ := h
  exact ⟨_,hp.flip,hc.flip hp.1.toLargerSide,by rw [slack_flip hp.1.toLargerSide,he,neg_zero,zero_div]⟩

theorem bridges (hu : u∈unitBox) (hv : v∈unitBox) :
    ∀ᶠt in 𝓝[>] (0:ℝ),JoinedIn U (bundle t u) (bundle t v) := by
  let g := fun a:ℝ=>(1-a) • u+a • v
  have hs : ∀a∈Icc 0 1,g a∈unitBox := by
    intro a ha
    exact unit_convex hu hv (sub_nonneg.mpr ha.2) ha.1 (by ring)
  have hc : Continuous g := by unfold g;fun_prop
  have h₁ : ∀ᶠt in 𝓝 (0:ℝ),∀a∈Icc 0 1, 0<t → a∈Icc 0 1 → bundle t (g a)∈U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a ha
    have he : ContinuousAt (fun w:Plane=>(w.1,g w.2)) (0,a) := by fun_prop
    filter_upwards [he.eventually (thin (hs a ha))] with w hw ht hh
    exact hw ht (hs _ hh)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht ht'
  let f := fun a=>bundle t (g a)
  have hf : ContinuousOn f (Icc 0 1) := by
    intro a ha
    have hw : ContinuousAt (fun r=>(t,g r)) a := by fun_prop
    exact ((bundle_cont (t:=t) (hs a ha)).comp_of_eq hw rfl).continuousWithinAt
  have h₀ : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₂ : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hp := ((convex_Icc (0:ℝ) 1).isPathConnected ⟨_,h₀⟩).image' hf
  have hh : f '' Icc 0 1⊆U := image_subset_iff.mpr fun a ha=>ht _ ha ht' ha
  simpa [f,g] using (hp.joinedIn _ (mem_image_of_mem f h₀) _ (mem_image_of_mem f h₂)).mono hh

theorem Interior.matches (h : Interior x p) (hc : Central p) (hz : slack p=0) :
    ∀ᶠt in 𝓝[>] (0:ℝ),JoinedIn U x.val (bundle t (coord p)) := by
  let w := h.1.toLargerSide
  have hd : Continuous (fun t=>load p t) := by unfold load;fun_prop
  let f := fun t=> (matched p t).R p.A
  have hf : Continuous f := by simp only [f,matched,shape,fit,lift,Params.R,Params.xNull];fun_prop
  obtain ⟨b,_,_,h₀⟩ := matched_plank w le_rfl (load_zero w).le
  have hi : f 0<p.R p.A := by change (matched p 0).R p.A<_;rw [h₀,mul_zero,zero_mul];exact h.1.top
  filter_upwards [(hd.continuousAt.eventually_mem (Iio_mem_nhds (load_zero w))).filter_mono nhdsWithin_le_nhds,
    (hf.continuousAt.eventually_mem (Iio_mem_nhds hi)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t ht hlt ht'
  obtain ⟨b,hb,he,hR⟩ := matched_plank w ht'.le ht.le
  have hpos : 0<f t := hR.trans_gt (mul_pos (mul_pos b.u_pos ht') (add_pos w.pos b.S_pos))
  let z := matched p t
  have he' : z.e=p.e := by
    change Shelf.red p p.A z.e=0 at he
    change Shelf.red p p.A p.e=0 at hz
    unfold Shelf.red at he hz
    linarith only [he,hz]
  have hj : z.j=p.j-(p.R p.A-f t) := by
    change z.j=p.j-(p.R p.A-z.R p.A)
    rw [z.R_expand w.pos.ne',p.R_expand w.pos.ne',he',show z.C=p.C from rfl,show z.t=p.t from rfl,
      show z.A=p.A from rfl, show z.q=p.q from rfl]
    ring
  have hval : base z=low p (p.R p.A-f t) := Prod.ext rfl (Prod.ext he' hj)
  have hm := h.cools hc hz ⟨(sub_pos.mpr hlt).le,sub_lt_self _ hpos⟩
  rw [←hval] at hm
  rw [own w]
  exact hm.2

theorem Balanced.equal (h : Balanced x) (k : Balanced y) : JoinedIn U x.val y.val := by
  obtain ⟨p,hp,hc,he⟩ := h
  obtain ⟨r,hr,hd,hf⟩ := k
  have hu := bridges (coord_in hp.1.toLargerSide hc) (coord_in hr.1.toLargerSide hd)
  obtain ⟨t,ht,ha,hb⟩ := (hu.and ((hp.matches hc he).and (hr.matches hd hf))).exists
  exact (ha.trans ht).trans hb.symm

end Chambers.Ascend.Duets.OneEach