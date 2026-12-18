import HoldJet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Cut Wheel
open Rich (den den_peg free_den)
open Glide (I Q F T force extra addend sc ce)
variable {P : Base} {B:Plane} {l:ℝ} {p : Plane} {K : Set Plane}
def Pass (P : Base) (B : Plane) (l:ℝ) :=
  (∀p,0≤form P B p) ∧ ∀p,axis l p≠0 → 0<form P B p
theorem bonus_eq (hx : axis l p=0) : bonus P l p=spin P.W p := by
  rw [bonus,hx,spin,Glide.force]
  unfold axis wedge at *
  linear_combination (F P p).2*hx

theorem ca (P : Base) (B:Plane) (l:ℝ) : Continuous (fun w:ℝ×Plane=>amount P B l w.1 w.2) := by
  unfold amount form SecWeak.D inner bonus axis Glide.divF F Q T I;fun_prop
theorem enough (h : Sectorial P) (hd : Pass P B l) (hg : Guard P.W K) :
    ∃e,∀p∈rim K,0<amount P B l e p := by
  have hh : ∀ᶠ e in 𝓝 (0:ℝ),∀p∈rim K,0<e → 0<amount P B l e p := by
    apply hg.compact_rim.eventually_forall_of_forall_eventually
    intro p hp
    by_cases hx : axis l p=0
    · have hs : 0<bonus P l p := by
        rw [bonus_eq hx]
        apply (hg.moving hp).resolve_right
        intro he
        rw [h.knot K hg p hp he] at hx
        simp [axis] at hx
      have hc : Continuous (fun w:ℝ×Plane=>bonus P l w.2) := by unfold bonus axis Glide.divF F Q T I;fun_prop
      filter_upwards [(hc.continuousAt (x:=(0,p))).eventually_const_lt hs] with z hz he
      exact add_pos_of_nonneg_of_pos (hd.1 _) (mul_pos he hz)
    have ht : 0<amount P B l 0 p := by simpa [amount] using hd.2 p hx
    exact (((ca P B l).continuousAt (x:=(0,p))).eventually_const_lt ht).mono (fun _ h _=>h)
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hq⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,fun p hp=>hq p hp he⟩
variable (P : Base) (B:Plane) (l u : ℝ)
def lift (e : ℝ) (x : Plane) := jet P B l u x+e • addend P x
theorem lifted (h : den P p≠0) (e : ℝ) :
    reaction P (lift P B l u e) (stage (E B)) p=reaction P (jet P B l u) (stage (E B)) p+e • extra P p := by
  have hd:=((smooth P B l u h).differentiableAt one_ne_zero).hasFDerivAt.add
    ((((sc P).differentiable one_ne_zero p).hasFDerivAt).const_smul e)
  change HasFDerivAt (lift P B l u e) _ p at hd
  rw [extra,stage_reaction,stage_reaction,stage_reaction,hd.fderiv,show changeAt 0 p=0 from sub_self _]
  ext <;>simp [Lyap.homD,lift] <;>ring


def value (z:ℝ×Plane) := main P B l u z.2+z.1*wedge (extra P z.2) (vel P.W z.2)
variable {P B l u}
theorem cv : Continuous (value P B l u) := by
  have ha:=ca P B l
  have he:=ce P
  have hb : Continuous (amount P B l u) := ha.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun z:ℝ×Plane=>vel P.W z.2) := by unfold vel hom;fun_prop
  unfold value main wedge
  exact ((continuous_snd.snd.pow 2).mul (hb.comp continuous_snd)).add (continuous_fst.mul
    (((he.comp continuous_snd).fst.mul hc.snd).sub ((he.comp continuous_snd).snd.mul hc.fst)))
theorem edge (h : Sectorial P) (hp:0<amount P B l u p) (hc:cone P p) (hn:p≠0) :
    ∀ᶠ z:ℝ×Plane in 𝓝 (0,p),0<z.1 → 0<amount P B l u z.2 → cone P z.2 → z.2≠(1,0) → 0<value P B l u z := by
  rcases eq_or_ne p.2 0 with hy|hy
  · have hv:=Glide.axis P h.pos hc hn hy
    have ht : Continuous (fun z : ℝ×Plane=>(P,z.2,extra P z.2)):=by have:=ce P;fun_prop
    filter_upwards [(ht.tendsto (0,p)).eventually (open_complete.eventually_mem hv)] with z hz he hs hh hn
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hs.le)
      (mul_pos he ((hz.pass hh).resolve_right (fun e=>hn e.2)))
  have hv : 0<value P B l u (0,p):=by simpa [value,main] using mul_pos (sq_pos_of_ne_zero hy) hp
  exact (cv.continuousAt.eventually_const_lt hv).mono (fun _ h _ _ _ _=>h)

theorem out (h : Sectorial P) (hh : Pass P B l) (hg : Guard P.W K) :
    ∃V,outward P (E B) V K := by
  obtain ⟨u,hu⟩ := enough h hh hg
  have hy : ∀ᶠ e in 𝓝 (0:ℝ),∀ x∈rim K,0<e → 0<amount P B l u x → cone P x → x≠(1,0) → 0<value P B l u (e,x) :=
    hg.compact_rim.eventually_forall_of_forall_eventually fun _ hx=>
      edge h (hu _ hx) (h.cone hg (Guard.rim_closure hx)) (hg.nonzero hx.1)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hv⟩ := (hpos.and (hy.filter_mono nhdsWithin_le_nhds)).exists
  have hs {x : Plane} (hx : den P x≠0) : ContDiffAt ℝ 1 (lift P B l u e) x :=
    (smooth P B l u hx).add ((sc P).contDiffAt.const_smul e)
  have ha : vertical P (lift P B l u e (1,0)) := by
    rw [lift,peg,zero_add]
    simpa [Glide.lift,Glide.peg] using Glide.vert P h.pos he
  refine ⟨_,ha,hs (den_peg h.pos),fun x hx=>?_⟩
  have hz:=free_den h hg hx
  refine ⟨hs hz,?_⟩
  rcases eq_or_ne x (1,0) with rfl|hr
  · rw [peg_reaction];exact ha.corner h.pos
  left
  have hh:=hv _ hx he (hu _ hx) (h.cone hg (Guard.rim_closure hx)) hr
  unfold value at hh
  rw [←djet P B l u hz] at hh
  rw [lifted P B l u hz]
  unfold wedge at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [hh]

theorem excludes (hd : 0<P.d) (h : Sectorial P) (hh : Pass P B l) {L : ℝ→Base} (h₀ : L 0=P) (h₁ : HasDerivAt L (E B) 0)
    (he : ∃ᶠ t in 𝓝[>] (0:ℝ),FreeWall (L t)) : ∀K,¬Guard P.W K :=
  outward.past (fun _ hg=>out h hh hg) h hd h₀ h₁ he
end Chambers.Sct.Hold