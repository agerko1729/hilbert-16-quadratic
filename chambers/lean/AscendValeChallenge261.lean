import AscendValeRangeCore261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}


variable {f : Coeff} {b : Bool} {a : Patch → Plane}
variable {F : Patch × ℝ → Patch} {J c : ℝ}

theorem Outer.carries (h : Outer p a F c J) (hg : Mark p) (ha : Pin p (vertex p) a)
    (hJ : Core p (vertex p) J)
    (hF : ContinuousAt F (code p,0)) (ho : F (code p,0)=code p)
    (hd : ∀ z t,depth (F (z,t))=depth z) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),z.1∈roadbed f b a J → 0<z.2 →
      Core (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J ∧
      Above (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J := by
  have hh : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  have he := (Germ.true_sink hg ha).and (hJ.stays hg ha)
  rw [←ho] at he
  filter_upwards [hh.eventually (hF.eventually he),h.progress (f:=f) (b:=b)] with z hw hz hs ht
  obtain ⟨he,htr⟩ := hw.1 ((hd ..).trans_lt (dock_depth hs.1))
  exact ⟨hw.2,hz hs ht he htr hw.2⟩

def steering (d : Base) (z : Patch × ℝ) : Patch := forward d z.1 z.2

theorem Outer.ordinary {d : Base} (h : Outer p a (steering d) c J)
    (hg : Mark p) (hu : 0<Shelf.grade p) (ha : Pin p (vertex p) a)
    (hJ : Core p (vertex p) J) (hc : (c,code p)∈closure (roadbed f b a J))
    (hd : Tangent p d) (hs : Seat p b d) : Course f b p d := by
  obtain ⟨L,hL,hl⟩ := up_test hg hu hJ.1
  rw [←ha.point] at hl
  have ht := (echo_cont hg.toArea.toIndex ha hg.zero (hJ.2.1 L ⟨hL.1,hL.2.le⟩)).eventually_mem (Ioi_mem_nhds hl)
  rw [←start d (code p)] at ht
  have hk : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  have he := (forward_reg d (code p,0)).continuousAt
  apply launch hg ha hc (fun _ h=>h.1) hd hs
  filter_upwards [hk.eventually (he.eventually ht),
    h.carries (f:=f) (b:=b) hg ha hJ he (start d _) (depth_same d)] with z hz hy hw ht
  obtain ⟨hj,hh⟩ := hy hw ht
  exact hj.breach hL hz hh

theorem held : Held f b p := fun _ h _=>index_tight h.toMark.toArea.toIndex

theorem Selected.challenge (h : Selected f b p) (hn : ¬Fold f b p) :
    ∃ c J i,Cross p (vertex p) c ∧ deriv (δ p (vertex p)) c<0 ∧ Down p (vertex p) c J ∧
      i∈Ico (0:ℝ) 1 ∧ Seat p b (wind p i) ∧
      ∀ a, Pin p (vertex p) a → (c,code p)∈closure (roadbed f b a J) ∧
        ¬Outer p a (steering (wind p i)) c J := by
  have hg := h.2.1.grows h.1.toMark
  obtain ⟨u⟩ := h.1.arrive (index_tight h.1.toMark.toArea.toIndex)
  have hc := u.regular h.1.toMark hg
  have hs := (u.falls hc).lt_of_ne (fun hh=>hn ⟨h.1,u,hc,hh⟩)
  obtain ⟨R,hR,hr⟩ := u.space h.1 hn (fun he=>((grade_pos h.1.toMark).mp hg).ne' he.1)
  obtain ⟨J,hj,hJ⟩ := first_range hc hs hR
  obtain ⟨i,hi,hv⟩ := h.1.seats_up hg
  refine ⟨u.c,J,i,hc,hs,hJ,hi,hv,?_⟩
  intro a ha
  have ht := u.roadbed ha hJ.1 (hr.mono fun n hn=>hj.trans hn)
  exact ⟨ht,fun hh=>h.stuck held hi (hh.ordinary h.1.toMark hg ha hJ.2.1 ht (tangent h.1.toMark i) hv)⟩

theorem Gate.quintic (h : Gate f b p) (hz : Hopf.first (model p) (vertex p)=0)
    (hs : 5<Focused.strength p) :
    ∃ J, Down p (vertex p) 0 J ∧ ∀ a,Pin p (vertex p) a → (0,code p)∈closure (roadbed f b a J) := by
  have he : ¬Fold f b p := fun hh => ((grade_pos h.toMark).mp (hh.contact.grows h.toMark)).ne' hz
  obtain ⟨u⟩ := h.arrive (index_tight h.toMark.toArea.toIndex)
  have hv := u.shrinks h.toMark hz
  obtain ⟨R,hR,hr⟩ := u.space h he (fun h=>hs.ne' h.2)
  rw [hv] at hR
  obtain ⟨J,hj,hJ⟩ := second_range h.toMark hz hs hR
  refine ⟨J,hJ,fun a ha=>?_⟩
  simpa only [hv] using u.roadbed ha (hv.trans_lt hJ.1) (hr.mono fun n hn=>hj.trans hn)

variable {f : Coeff} {b : Bool} {a : Patch → Plane}
variable {F : Patch × ℝ → Patch} {J : ℝ}

structure Transport (p : Params) (b : Bool) (F : Patch × ℝ → Patch) : Prop where
  smooth : ContDiffAt ℝ 1 F (code p,0)
  start : ∀ z,F (z,0)=z
  fixed : ∀ z t,depth (F (z,t))=depth z
  rising : 0<deriv (fun t=>Shelf.grade (form (F (code p,t)))) 0
  safe : ∀ᶠ z in 𝓝 (code p,(0:ℝ)),0<z.2 → side (form z.1) b → side (form (F z)) b

theorem transport (h : Mark p) {d : Base} (ht : Tangent p d) (hs : Seat p b d)
    (hd : 0<deriv (fun t=>Shelf.grade (move p d t)) 0) : Transport p b (steering d) :=
  ⟨(forward_reg d (code p,0)).contDiffAt,start d,depth_same d,hd,
    (hs.maintains h.toArea ht).mono fun _ hz ht hv => hz ht (.inr hv)⟩

theorem Outer.promotes (ht : Outer p a F 0 J) (h : Gate f b p)
    (hz : Hopf.first (model p) (vertex p)=0) (hs : 5<Focused.strength p)
    (ha : Pin p (vertex p) a) (hj : Core p (vertex p) J) (hc : (0,code p)∈closure (roadbed f b a J))
    (hF : Transport p b F) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Gate f b (form (F (code p,t))) ∧ 0<Shelf.grade (form (F (code p,t))) := by
  let x : ℝ × Patch := (0,code p)
  let g : (ℝ × Patch) × ℝ → Patch × ℝ := fun z => (z.1.2,z.2)
  let A := F ∘ g
  have hg : ContDiffAt ℝ 1 g (x,0) := contDiffAt_fst.snd.prodMk contDiffAt_snd
  have hA : ContDiffAt ℝ 1 A (x,0) := hF.smooth.comp (f:=g) (x,0) hg
  have ho : A (x,0)=code p := hF.start _
  have he : ∀ y∈roadbed f b a J,A (y,0)∈dock f b := by
    intro y hy;change F (y.2,0)∈dock f b;rw [hF.start];exact hy.1
  have hw := nearby_win (b:=b) h.toMark ha
  rw [←ho] at hw
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),Gate f b (form (A (x,t))) := by
    apply row h.toMark hc he hA ho (Eventually.of_forall fun t => (hF.fixed ..).trans (depth_zero h.toMark))
    filter_upwards [ht.carries (f:=f) (b:=b) h.toMark ha hj hF.smooth.continuousAt (hF.start _) hF.fixed,
      Germ.bright h.toMark ha hs hz hF.smooth hF.start hF.fixed hF.rising,
      hg.continuousAt.eventually hF.safe,hA.continuousAt.eventually hw] with z hc hi hv hw he ht
    have hp := hv ht he.1.2.2
    obtain ⟨hk,hh⟩ := hc he ht
    obtain ⟨u,hu,hr,_⟩ := he.2.2
    have hv : z.1.1∈Ioo 0 J := hu ▸ ⟨u.mid.ray.pos,hr⟩
    have hc := hk.breach hv (hi (hu ▸ u.mid) ht) hh
    exact ⟨hw ((hF.fixed ..).trans_lt (dock_depth he.1)) hp hc,hp⟩
  have h₀ : Shelf.grade (form (F (code p,0)))=0 := by rw [hF.start,form_code];exact (grade_eq_zero h.toMark).mpr hz
  exact hh.and (after_rise h₀ hF.rising)

end Chambers.Ascend.Basin.Vale
