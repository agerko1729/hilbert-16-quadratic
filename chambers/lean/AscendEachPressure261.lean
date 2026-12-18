import AscendEachLocate261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

open Bautin.Sky (railB res)
open Bautin.Sky.Press (north)

theorem Alert.force (h : Alert x p) (u : Flight p.flipped) : flow p<0 := by
  let hw := h.close.side
  obtain ⟨b,hb⟩ := h.close.plank
  have hu := h.close.flip.plank.choose_spec.mixed u
  rw [flip_level hw,flip_flow hw] at hu
  by_contra! hf
  have he : flow p=0 := le_antisymm (by linarith only [(le_div_iff₀ hw.pos).mp hu.1]) hf
  have ht : level p=1 := hb.level.2.eq_of_not_lt (fun hl=>by simpa [he] using hu.2 hl)
  have hz : rail₀ p=north p := by rw [rail₀,ht,eq_one hw]
  have he : railB p (north p)=0 := hz ▸ he
  have hm := hz ▸ hb.at_zero
  obtain ⟨a,k⟩ := h.mark
  rcases h.close.top.eq_or_lt with ha|ha
  · exact Bautin.Sky.Press.constant_impossible hw (h.flat k ha.symm).2 h.box.choose_spec
      (north_facts hw).1 he hm
  obtain ⟨r,h₁,h₂⟩ := h.positive k ha
  apply bad_rise hw ⟨r,h₁,h₂.le⟩ (fun _ hy=>(k.toWell.sign_R (k.upper.trans hy)).2.mpr hy)
  intro y _
  rw [linear hw,he,hm,zero_mul,add_zero]

theorem Alert.back (h : Alert x p) :
    ∀ᶠv in 𝓝 (base p), Close x (fit p v) → circuit (model (fit p v)) → Nonempty (Flight (fit p v).flipped) := by
  let hw := h.close.side
  by_cases hc : circuit (model p)
  swap
  · have he := Limit.simple_no_circuit (fun t ht=>(h.pure t ht).ne') hw.infinity hc
    exact ((fit_cont p).continuousAt.eventually he).mono fun _ hi _ hc=>(hi hc).elim
  obtain ⟨u⟩ := (hw.circuit_emits h.pure hc).resolve_left h.project.1
  have hf : ContinuousAt (fun v=>flow (fit p v)) (base p) := by
    have ht : unit p*p.A*J p≠0 := (mul_pos (mul_pos (bounds hw).2.2.2.2 hw.pos)
      (zero_lt_one.trans (bounds hw).2.2.1)).ne'
    change ContinuousAt (fun v : Base=>railB (fit p v)
      (angle p (res (fit p v) (angle p 0) 0/(unit p*v.1*J p)))) (base p)
    unfold railB res angle Bautin.Sky.dip Bautin.Sky.off Bautin.Sky.g
    simp only [fit,Params.k];fun_prop (disch:=assumption)
  filter_upwards [hf.eventually_mem (Iio_mem_nhds (h.force u)),
    (fit_cont p).continuousAt.eventually (Shelf.pure_near h.pure hw.infinity)] with v hv he hw hc
  exact (hw.side.circuit_emits he hc).resolve_left (fun hu=>hv.not_ge (hw.plank.choose_spec.mixed hu.some).1)

theorem clean_short (w : LargerSide p) (h : Pure (model p)) (ht : 0<p.R p.A) : Short p := by
  obtain ⟨m,he,hy⟩ := find_zero w
  let k := pure_well w h he hy
  exact fun _ h=>(k.sign_R h.1).1.mpr (h.2.trans ((k.sign_R w.pos).1.mp ht))

structure Support (x : U) (p : Params) : Prop where
  pure : Pure (model p)
  deep : 0<depth p
  room : 0<Shelf.room p p.A
  size : 1/2≤p.q
  hot : 0<p.R (-1)
  back : Close x p → circuit (model p) → Nonempty (Flight p.flipped)

theorem Alert.support (h : Alert x p) : ∀ᶠv in 𝓝 (base p),Support x (fit p v) := by
  let hw := h.close.side
  have hb := (div_pos_iff_of_pos_right (add_pos zero_lt_one hw.pos)).mp h.box.choose_spec.beta
  have hc : Continuous (fun v=> (fit p v).R (-1)) := by simp only [Params.R,Params.xNull,fit];fun_prop
  have hr : Continuous (fun v : Base=>Shelf.room p v.1) := by unfold Shelf.room;fun_prop
  have hd : Continuous (fun v : Base=>depth (fit p v)) := by simp only [depth,slack,Shelf.red,fit,Params.θ,Params.k,Params.t];fun_prop
  filter_upwards [(fit_cont p).continuousAt.eventually (Shelf.pure_near h.pure hw.infinity),
    hd.continuousAt.eventually_mem (Ioi_mem_nhds h.deep),hr.continuousAt.eventually_mem (Ioi_mem_nhds (zero_lt_one.trans h.room)),
    hc.continuousAt.eventually_mem (Ioi_mem_nhds hb),h.back] with v hv hd hr hc ha
  exact ⟨hv,hd,hr,show 1/2≤p.q by linarith only [h.tall.1],hc,ha⟩

theorem Close.keep (h : Close x p) (k : Support x p) (ht : 0<height p (base p)) (hd : ¬Danger p)
    (hc : ¬Nonempty (Flight p.flipped)) : Interior x p := by
  let hw := h.side
  have hs := (height_eq hw.hp).trans_gt ht
  have hv : 0<p.flipped.R p.flipped.A := by rw [flipped_top hw];exact div_pos k.hot (sq_pos_of_pos hw.pos)
  have he := (depth_sign hw.mirror).mp ((depth_back hw).mpr k.deep.le)
  apply h.live
  exact (show Tests.Pack p from ⟨h.plank,h.below,h.top⟩).valid ⟨h.flip.plank,h.flip.below,h.flip.top⟩
    (fun hi=>hc (k.back h hi)) ⟨hs,clean_short hw k.pure hs,hd⟩
    ⟨hv,clean_short hw.mirror (hw.pure_back k.pure) hv,h.flip.calm (.inl he)⟩

end Chambers.Ascend.Duets.OneEach
