import AscendShelfContinue261
import AscendShelfBack261
import AscendShelfPrepare261

/-! Local barriers on either side of the accessible
weak locus and on the circuit-free part. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
variable {x : U} {v : Site} {i b : ℝ}

theorem Approach.free (h : Approach x v) (hc : ¬circuit (model h.chart)) (i b : ℝ) :
    ∀ᶠ w in 𝓝 v,Barrier x i b w := by
  have hg := Limit.simple_no_circuit (fun x hx => (h.pure x hx).ne') h.range.infinity hc
  exact ((works (v:=v) h.range.left).eventually hg).mono (fun _ h _ _ hh => (h hh).elim)

theorem Approach.fore (h : Approach x v) (u : Flight h.chart) (hi : i<0) :
    ∀ᶠ w in 𝓝 v,Barrier x i 0 w := by
  filter_upwards [h.opposite_near u] with w hw k hp hc
  obtain ⟨u⟩ := (k.range.circuit_emits k.pure hc).resolve_right (hw k)
  have hg := (grade_neg k.focused).mpr (hp.first k.focused)
  have hn := ((k.glide_near i 0).eventually (k.opposite_near u)).filter_mono
    (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [k.earlier hi hg u,hn] with t ht hh
  exact ⟨ht.1,fun j hc => (j.range.circuit_emits j.pure hc).elim ht.2 (hh j)⟩

theorem Approach.lift_reg (h : Approach x v) (i b : ℝ) :
    ContinuousAt (fun w => liftRate (form w) i b) v := by
  have hA : 0<v.2.1 := h.range.pos
  have hk : 0<1-v.1.1 := sub_pos.mpr h.range.right
  have hr : 0<1+v.1.1-(1-v.1.1)*v.2.1 := h.room_pos
  have hs := (grade_reg h.range).continuousAt
  have hd : ContinuousAt (fun w => (form w).direction.A) v := by
    simp only [step,room,Params.k,form]
    fun_prop (disch:=positivity)
  have he := advance h.range h.room_pos
  have ht : ContinuousAt (fun w => scale (form w) (form w).A) v := by
    simp only [scale,room,Params.k,form]
    fun_prop (disch:=positivity)
  unfold liftRate
  have ha : ContinuousAt (fun w => (form w).A) v := continuousAt_snd.fst
  exact (((continuousAt_const.div hd he.ne').neg.mul (hs.div (continuousAt_const.add ha)
    (add_pos zero_lt_one h.range.pos).ne')).add ((continuousAt_const.mul ht).mul ha))

theorem Approach.aft (h : Approach x v) (u : Flight h.chart.flipped) (hn : (field x).cycles.encard=3)
    (hb : 0<b) (hj : 0<liftRate h.chart i b) : ∀ᶠ w in 𝓝 v,Barrier x i b w := by
  filter_upwards [h.forward_near u,(h.lift_reg i b).eventually_mem (Ioi_mem_nhds hj)] with w hw hj k _ hc
  obtain ⟨u⟩ := (k.range.circuit_emits k.pure hc).resolve_left (hw k)
  have he := ((k.glide_near i b).eventually (k.forward_near u)).filter_mono
    (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [k.behind hn hb hj u,he] with t ht hh
  exact ⟨ht.1,fun j hc => (j.range.circuit_emits j.pure hc).elim (hh j) ht.2⟩

theorem Approach.safe (h : Approach x v) (hn : (field x).cycles.encard=3)
    {S : Set Site} (hv : v∈closure S) (hG : ∀ w∈S,GoodPair x w)
    (h₅ : grade h.chart=0 → Focused.strength h.chart<5) :
    ∃ i b, (b=0 ∨ 0<b ∧ Nonempty (Flight h.chart.flipped)) ∧
      Prepared S v i b ∧ ∀ᶠ w in 𝓝 v,Barrier x i b w := by
  have ha := advance h.range h.room_pos
  by_cases hu : Nonempty (Flight h.chart)
  · obtain ⟨u⟩ := hu
    refine ⟨-h.chart.direction.A,0,.inl rfl,?_,h.fore u (neg_neg_of_pos ha)⟩
    rcases h.grade_le.lt_or_eq with hb|hb
    · exact persistent h hv (h.shadow u ((grade_neg h.focused).mp hb)) _ _
    exact (quintic h hv hG hb (h₅ hb)).self_of_nhds
  obtain ⟨i,hi,hh⟩ : ∃ i : ℝ, (0 < i ∨ grade h.chart=0) ∧ ∀ᶠ b in 𝓝 (0:ℝ),Prepared S v i b := by
    rcases h.grade_le.lt_or_eq with hb|hb
    · exact ⟨_,.inl ha,ordinary h hv hG hb⟩
    exact ⟨_,.inr hb,quintic h hv hG hb (h₅ hb)⟩
  by_cases hc : circuit (model h.chart)
  swap
  · exact ⟨i,0,.inl rfl,hh.self_of_nhds,h.free hc _ _⟩
  obtain ⟨u⟩ := (h.range.circuit_emits h.pure hc).resolve_left hu
  obtain ⟨b,hb,hP⟩ := (eventually_mem_nhdsWithin.and
    (hh.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  refine ⟨i,b,.inr ⟨hb,⟨u⟩⟩,hP,h.aft u hn hb ?_⟩
  apply add_pos_of_nonneg_of_pos _ (mul_pos (mul_pos hb (scale_pos _ _)) h.range.pos)
  rcases hi with hi|hi
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos hi ha).le)
      (div_nonpos_of_nonpos_of_nonneg h.grade_le (add_pos zero_lt_one h.range.pos).le)
  rw [hi,zero_div,mul_zero]

end Chambers.Ascend.Shelf