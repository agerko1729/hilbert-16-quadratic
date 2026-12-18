import HyperShape261

/-! Extraction of the admissible quartic data. The two real
root case has a strictly positive residual quadratic. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart Data
variable {f : Coeff} {p q : Plane} {w : Data}

theorem residual (h : Setup w) (hpos : 0 < det w.make w.p) (hneg : 0 < det w.make w.q)
    (hc : w.c < 0) (he : ∀ z ∈ zeros w.make, z = w.p ∨ z = w.q) :
    w.x*w.y < 0 ∧ w.gap < 0 := by
  have hs := h.c_sign.2.mp hc
  have hn (t : ℝ) : w.Q t ≠ 0 := by
    intro ht
    have ht' : t ≠ 0 := by intro hh; simp [Q,hh] at ht; simp [ht] at hs
    have hv : pt w.a t ∈ zeros w.make := (w.rectangular.root ht').mpr (by rw [h.poly,ht,mul_zero])
    rcases he _ hv with hh|hh
    · have h₀ := h.first.mpr hpos
      rw [←show t=w.x from congrArg Prod.fst hh,ht,mul_zero] at h₀
      exact lt_irrefl _ h₀
    have h₀ := h.second.mpr hneg
    rw [←show t=w.y from congrArg Prod.fst hh,ht,mul_zero] at h₀
    exact lt_irrefl _ h₀
  have hg : w.gap < 0 := by
    by_contra! hm
    let t := Real.sqrt w.gap
    have ht : t^2 = w.r^2-4*w.s := Real.sq_sqrt hm
    apply hn ((t-w.r)/2)
    unfold Q
    nlinarith only [ht]
  have hp : 0 < w.s := by simpa [Q] using gap_pos hg 0
  exact ⟨neg_of_mul_neg_left hs hp.le,hg⟩

theorem extract (h : Pair f p q) (hu : f ∈ U) (hf : Form f) (ha : f 6 ≠ 0) :
    Shape (data f p q) := by
  let w := data f p q
  obtain ⟨hw,hp,hq⟩ := frame h hf ha
  change Setup w at hw
  have he : Tilt.move w.make (f 4) = f := unshift h hf ha
  have hn : zeros f = zeros w.make := by rw [←he,Tilt.fixed]
  have hz (z : Plane) : det f z = det w.make z := by rw [←he,Tilt.index]
  have hc : w.c = f 5 := by
    have hh := congrArg (fun f : Coeff => f 5) he
    rw [Tilt.spec w.rectangular] at hh
    exact hh
  have hpos : 0 < det w.make w.p := by rw [←hz,hp]; exact h.source.2.1
  have hneg : 0 < det w.make w.q := by rw [←hz,hq]; exact h.sink.2.1
  have hb : Tilt.Base f p q := ⟨hf,⟨h.source.1,h.source.2.1⟩,⟨h.sink.1,h.sink.2.1⟩,
    h.other,hw.hn,by rw [←hp,←hq]; exact hw.ny⟩
  refine ⟨hw,?_,hw.first.mpr hpos,hw.second.mpr hneg,?_⟩
  · rcases hf.tags with ⟨_,hk,hc',_⟩|⟨hk,hc',hl⟩
    · exact .inl ⟨hk,hw.c_sign.1.mp (by rwa [hc])⟩
    right
    refine ⟨hk,residual hw hpos hneg (by rwa [hc]) ?_⟩
    intro z hz
    rw [hp,hq]
    exact h.positive (hn.symm.subset hz) (Tilt.noSad hu h hl z (hn.symm.subset hz))
  rcases lt_or_ge (w.x*w.y) 0 with hs|hs
  · exact .inl hs
  right
  have ht := (pos_of_mul_pos_right hw.same hs).le
  rw [hp,hq] at ht
  exact hb.order ht h.source.2.2 h.sink.2.2

namespace Data
def choice (w : Data) : ℝ := if w.x*w.y < 0 then Tilt.long w.make w.p w.q else Tilt.short w.make w.p w.q
def chosen (w : Data) := Tilt.move w.make w.choice

theorem Shape.nodes (h : Shape w) : Tilt.Nodes w.chosen w.p w.q := by
  unfold chosen choice
  split_ifs with ht
  · exact h.base.opposite (neg_of_mul_pos_right h.toSetup.same ht.le)
  exact h.base.forward (h.order.resolve_left ht)

end Data

theorem tilt_add (hf : Rect f) (t s : ℝ) : Tilt.move (Tilt.move f t) s = Tilt.move f (t+s) := by
  have hg : Rect (Tilt.move f t) := by simp [Tilt.spec hf,Rect]
  rw [Tilt.spec hg,Tilt.spec hf,Tilt.spec hf]
  funext i
  fin_cases i <;> simp <;> ring

theorem chosen_join (h : Pair f p q) (hu : f ∈ U) (hv : Wheel.NoOrbit f) (hf : Form f) (ha : f 6 ≠ 0) :
    JoinedIn U f (data f p q).chosen := by
  let w := data f p q
  obtain ⟨_,hp,hq⟩ := frame h hf ha
  have hN := (extract h hu hf ha).nodes
  have he : Tilt.move f (w.choice-f 4) = w.chosen := by
    calc Tilt.move f (w.choice-f 4) = Tilt.move (Tilt.move w.make (f 4)) (w.choice-f 4) := by rw [unshift h hf ha]
         _ = w.chosen := by rw [tilt_add w.rectangular,add_sub_cancel]; rfl
  change Tilt.Nodes w.chosen w.p w.q at hN
  rw [hp,hq] at hN
  rw [←he] at hN ⊢
  exact Tilt.paired hu hv hf h hN.pair hN.nofocus

end Chambers.Duet.Hyper
