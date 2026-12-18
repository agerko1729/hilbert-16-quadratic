import AscendDuetMix261
import AscendShelfGuard261

/-! A tilt just beyond exact compensation protects the
    passive orbit and retains the active signs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (Site balance liftRate velocity Approach)
variable {x y : U} {v w : Site} {i b t : ℝ} {S : Set Site}

theorem flat_frame (h : Approach x v) : Flat (param v) := ⟨h.range,h.focused,h.pure,h.room_pos⟩

theorem Flat.near (h : Flat (param v)) : ∀ᶠw in 𝓝 v,w.2.2.2=0 → Flat (param w) := by
  have hr : Continuous (fun w : Site=>Shelf.room (param w) (param w).A) := by
    unfold Shelf.room Params.k param Shelf.form;fun_prop
  filter_upwards [Shelf.valid h.toLargerSide h.focus.amplitude,
    (Shelf.works h.left).eventually (Shelf.pure_near h.pure h.toLargerSide.infinity),
    hr.continuousAt.eventually_mem (Ioi_mem_nhds h.room)] with w hw hp hh he
  exact ⟨hw.1,Shelf.focus hw.1 hw.2 hp he,hp,hh⟩

theorem leaning {p : Params} (h : Flat p) (hb : b<0) (hj : liftRate p i b<0) :
    Gain p (velocity p (i/p.direction.A) b) := by
  have ha := Shelf.advance h.toLargerSide h.room
  have he := mul_neg_of_neg_of_pos hb (Shelf.scale_pos p p.A)
  unfold liftRate at hj
  generalize i/p.direction.A=s at hj ⊢
  simp only [Gain,velocity,Shelf.rate,Bautin.Sky.Press.V]
  constructor
  · linarith only [mul_neg_of_pos_of_neg ha he]
  have hz := mul_neg_of_pos_of_neg ha hj
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

theorem sliding (h : Flat (param (Shelf.glide i b w t))) (hb : b<0)
    (hj : liftRate (param (Shelf.glide i b w t)) i b<0) : Maintains (Shelf.glide i b w) t := by
  let u := Shelf.glide i b w t
  let p := param u
  have hv : i/p.direction.A*p.direction.A=i :=
    div_mul_cancel₀ _ (Shelf.advance h.toLargerSide h.room).ne'
  have hm := Shelf.rates h.toLargerSide h.focus h.room (i/p.direction.A) b
  change HasDerivAt (fun s=>base (param (Shelf.glide (i/p.direction.A*p.direction.A) b u s)))
    (velocity p (i/p.direction.A) b) 0 at hm
  rw [hv] at hm
  have hd := hm.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  refine ⟨_,?_,leaning h hb hj⟩
  simpa only [Function.comp_def,one_smul,u,Shelf.action,add_sub_cancel] using hd

theorem pressed (h : Approach y v) (hb : b<balance h.chart) :
    b<0 ∧ ∀ᶠ w in 𝓝 v,liftRate (param w) h.chart.direction.A b<0 := by
  have ha := h.range.pos
  have hs := Shelf.scale_pos h.chart h.chart.A
  have hh : balance h.chart≤0 := div_nonpos_of_nonpos_of_nonneg h.grade_le (by positivity)
  have fe : liftRate h.chart h.chart.direction.A b<0 := by
    unfold liftRate
    rw [div_self (Shelf.advance h.range h.room_pos).ne',←Shelf.cancel_balance h.range]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb hs) ha]
  exact ⟨hb.trans_le hh,(h.lift_reg _ _).eventually_mem (Iio_mem_nhds fe)⟩

def Luminous (S : Set Site) (v : Site) (i b : ℝ) :=
  ∃ (r : ℝ) (K : Set (Site × ℝ)), (v,r)∈closure K ∧ (∀ w∈K,w.1∈S) ∧
    ∀ᶠ z in 𝓝 ((v,r),(0:ℝ)),z.1∈K → 0<z.2 →
      Focused (param (Shelf.glide i b z.1.1 z.2)) → Signal (Shelf.glide i b z.1.1 z.2)

theorem lit (h : Approach y v) (hv : v∈closure S) (hg : ∀ w∈S,Mix x y w)
    (hh : Shelf.grade h.chart<0 ∨ Focused.strength h.chart<5) :
    ∀ᶠb in 𝓝 (balance h.chart),Luminous S v h.chart.direction.A b := by
  rcases h.grade_le.lt_or_eq with hn|hz
  · filter_upwards [Shelf.balanced h hv (fun w hw=>(hg w hw).2) hn] with b hb
    obtain ⟨r,K,hK,hS,hP⟩ := hb
    exact ⟨r,K,hK,hS,hP.mono fun _ hp hK ht hh => .inr (hp (mem_insert_of_mem _ hK) ht hh)⟩
  have h₅ := hh.resolve_left hz.ge.not_gt
  have hd : Continuous (fun w : Site=>Focused.strength (param w)) := by
    unfold Focused.strength param Shelf.form;fun_prop
  have hl : ∀ᶠw in 𝓝 v,Focused (param w) → Signal w := by
    filter_upwards [Shelf.high h ((Shelf.grade_zero h.focused).mp hz) h₅,
      hd.continuousAt.eventually_mem (Iio_mem_nhds h₅)] with w hw he hf
    rcases lt_trichotomy (Shelf.grade (param w)) 0 with hs|hs|hs
    · exact .inr (hw hf hs)
    · exact .inl (rising hf (.inr ⟨hs,he⟩))
    exact .inl (rising hf (.inl hs))
  apply Eventually.of_forall
  intro b
  refine ⟨0,S ×ˢ Set.univ,by rw [closure_prod_eq];exact ⟨hv,subset_closure (mem_univ _)⟩,fun _ h => h.1,?_⟩
  have he := (analyticAt_fst.comp (Shelf.slide_reg (r:=0) h h.chart.direction.A b)).continuousAt.tendsto
  change Tendsto (fun z : (Site × ℝ) × ℝ=> Shelf.glide h.chart.direction.A b z.1.1 z.2)
    (𝓝 ((v,0),0)) (𝓝 (Shelf.glide _ _ v 0)) at he
  rw [Shelf.same] at he
  exact (he.eventually hl).mono fun _ hh _ _ => hh

end Chambers.Ascend.Duets