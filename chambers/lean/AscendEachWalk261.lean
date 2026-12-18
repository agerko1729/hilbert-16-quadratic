import AscendEachWiden261

/-! Polygonal paths of pairs. A continuous path need be
    checked only at close points with a possible unit return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
variable {x : U} {p : Params} {a d t : ℝ}

abbrev target (p : Params) (a d : ℝ) := fit p (place p a d)
def width (p : Params) (a d : ℝ) := (1-a)*speed p-d

theorem depth_sign (h : LargerSide p) : depth p≤0 ↔ slack p≤0 := by
  rw [depth,div_le_iff₀ (neg_pos.mpr h.theta),zero_mul]
theorem depth_back (h : LargerSide p) : depth p.flipped≤0 ↔ 0≤depth p := by
  rw [depth_sign h.mirror,slack_flip h,div_le_iff₀ h.pos,depth,le_div_iff₀ (neg_pos.mpr h.theta),zero_mul,zero_mul,neg_nonpos]
theorem depth_zero (h : LargerSide p) : depth p=0 ↔ slack p=0 := by
  simp [depth,h.theta.ne]

theorem orient (h : Close x (target p a d)) :
    depth (target p a d)=d ∧ opening (target p a d)=width p a d ∧ level (target p a d)=level p := by
  obtain ⟨he,hP⟩ := geometry h.plank.choose_spec
  exact ⟨he,by unfold opening width speed;rw [he,hP];rfl,
    level_eq (r:=p) h.side rfl rfl hP⟩

def margin (p : Params) (a d : ℝ) := -a*(product p-1)<d ∧ d<product p-1

theorem heat (h : Close x (target p a d)) (hd : margin p a d) :
    0<(target p a d).R a ∧ 0<(target p a d).flipped.R (target p a d).flipped.A := by
  let r := target p a d
  let v := h.plank.choose_spec
  obtain ⟨he,hP⟩ := geometry v
  obtain ⟨hb,hc⟩ := v.heat
  rw [he,hP] at hb hc
  have ha := h.side.pos
  have hθ := neg_pos.mpr h.side.theta
  change 0<r.R r.A ∧ _
  rw [flipped_top h.side,hc,hb]
  exact ⟨mul_pos (mul_pos hθ ha) (sub_pos.mpr hd.2),
    div_pos (mul_pos hθ (show 0<a*(product p-1)+d by linarith only [hd.1])) (sq_pos_of_pos ha)⟩

def Clear (p : Params) := ¬Danger p ∧ ¬Danger p.flipped

theorem back_floor (w : Close x p) (ha : p.A≤a₁ p.q) : Short p.flipped := by
  apply w.flip.plank.choose_spec.short
  change p.k≤1/p.A*(1+p.q)
  rw [one_div_mul_eq_div,le_div_iff₀ w.side.pos,mul_comm]
  exact (le_div_iff₀ (left_k w.side)).mp ha

theorem expand (h : Strong p) (w : Close x (target p a d)) (ha : p.A≤a) (hb : a≤a₁ p.q)
    (hd : d≤depth p ∨ a₀ p.q≤a) (ht : margin p a d) (hf : 0≤width p a d)
    (hg : width p a d<opening p ∨ width p a d=0) (hk : Clear (target p a d)) :
    model (target p a d)∈U := by
  obtain ⟨he,hf',hl⟩ := orient w
  have hs := hl.trans_lt h.strict
  obtain ⟨ht,hu⟩ := heat w ht
  apply w.valid
  · refine ⟨ht,?_,hk.1,?_⟩
    · rcases hd with hd|hd
      · exact widen h w ha hd
      exact w.plank.choose_spec.short ((div_le_iff₀ (add_pos zero_lt_one h.left)).mp hd)
    rcases hg with hg|hg
    · exact expand_flight h w ha (hf'.trans_lt hg)
    exact w.no_front hs (hf'.trans hg).le
  exact ⟨hu,back_floor w hb,hk.2,w.no_back hs (hf'.trans_ge hf)⟩

theorem to_left (h : Strong p) (w : Close x (target p p.A d)) (ha : p.A≤a₁ p.q)
    (hd : d<depth p) (ht : margin p p.A d) (hf : width p p.A d≤0) (hk : Clear (target p p.A d)) :
    model (target p p.A d)∈U := by
  let r := target p p.A d
  obtain ⟨he,hf',hl⟩ := orient w
  have hs := hl.trans_lt h.strict
  obtain ⟨ht,hu⟩ := heat w ht
  apply w.valid
  · exact ⟨ht,widen h w le_rfl hd.le,hk.1,w.no_front hs (hf'.trans_le hf)⟩
  refine ⟨hu,back_floor w ha,hk.2,?_⟩
  rintro ⟨u⟩
  have hP := h.plank.choose_spec.place
  have hj : r.j=p.j := congrArg (fun z:Base=>z.2.2) hP
  have he : p.e<r.e := by
    have he₀ := congrArg (fun z:Base=>z.2.1) hP
    change _=p.e at he₀
    rw [←he₀]
    change weight p*(1-p.A)-p.θ*(p.A-1-depth p)<weight p*(1-p.A)-p.θ*(p.A-1-d)
    linarith only [mul_lt_mul_of_neg_left hd h.theta]
  apply h.flip.unfenced
  refine ahead h.toLargerSide.mirror u rfl rfl rfl ?_ ?_
  · exact div_lt_div_of_pos_right (neg_lt_neg he) h.pos
  change r.j/p.A^2≤p.j/p.A^2
  rw [hj]

theorem along (h : Interior x p) {A D : ℝ → ℝ} {s : ℝ} (hs : s≤t)
    (ha : Continuous A) (hd : Continuous D) (hA : A s=p.A) (hD : D s=depth p)
    (hh : ∀u∈Ioc s t,Close x (target p (A u) (D u)) → model (target p (A u) (D u))∈U) :
    Interior x (target p (A t) (D t)) := by
  let g := fun u=>place p (A u) (D u)
  have hc : Continuous g := by unfold g place;fun_prop
  have he : g s∈slice x p := by unfold g;rw [hA,hD,h.1.plank.choose_spec.place];exact h
  exact follow he (fun _ _=>hc.continuousAt) hh _ ⟨hs,le_rfl⟩

end Chambers.Ascend.Duets.OneEach