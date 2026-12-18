import RichGain261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Cut Wheel
open Glide (extra addend sc ce)
variable (P : Base) (u : ℝ) {p : Plane}
def lift (e : ℝ) (x : Plane) := jet P u x+e • addend P x
theorem lifted (h : den P p≠0) (e : ℝ) :
    reaction P (lift P u e) (stage (E P)) p=reaction P (jet P u) (stage (E P)) p+e • extra P p := by
  have hd:=((smooth P u h).differentiableAt one_ne_zero).hasFDerivAt.add
    ((((sc P).differentiable one_ne_zero p).hasFDerivAt).const_smul e)
  change HasFDerivAt (lift P u e) _ p at hd
  rw [extra,stage_reaction,stage_reaction,stage_reaction,hd.fderiv,show changeAt 0 p=0 from sub_self _]
  ext <;>simp [Lyap.homD,lift] <;>ring


def value (z:ℝ×Plane) := main P u z.2+z.1*wedge (extra P z.2) (vel P.W z.2)
variable {P u} {K : Set Plane}
theorem cv : Continuous (value P u) := by
  have ha:=ca P
  have he:=ce P
  have hb : Continuous (amount P u) := ha.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun z:ℝ×Plane=>vel P.W z.2) := by unfold vel hom;fun_prop
  unfold value main wedge
  exact ((continuous_snd.snd.pow 2).mul (hb.comp continuous_snd)).add (continuous_fst.mul
    (((he.comp continuous_snd).fst.mul hc.snd).sub ((he.comp continuous_snd).snd.mul hc.fst)))
theorem edge (h : Sectorial P) (hp:0<amount P u p) (hc:cone P p) (hn:p≠0) :
    ∀ᶠ z:ℝ×Plane in 𝓝 (0,p),0<z.1 → 0<amount P u z.2 → cone P z.2 → z.2≠(1,0) → 0<value P u z := by
  rcases eq_or_ne p.2 0 with hy|hy
  · have hv:=Glide.axis P h.pos hc hn hy
    have ht : Continuous (fun z : ℝ×Plane=>(P,z.2,extra P z.2)):=by have:=ce P;fun_prop
    filter_upwards [(ht.tendsto (0,p)).eventually (open_complete.eventually_mem hv)] with z hz he hs hh hn
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hs.le)
      (mul_pos he ((hz.pass hh).resolve_right (fun e=>hn e.2)))
  have hv : 0<value P u (0,p):=by simpa [value,main] using mul_pos (sq_pos_of_ne_zero hy) hp
  exact (cv.continuousAt.eventually_const_lt hv).mono (fun _ h _ _ _ _=>h)

theorem out (h : Sectorial P) (hd : 0<P.d) (hg : Guard P.W K) :
    ∃V,outward P (E P) V K := by
  obtain ⟨u,hu⟩ := enough h hd hg
  have hy : ∀ᶠ e in 𝓝 (0:ℝ),∀ x∈rim K,0<e → 0<amount P u x → cone P x → x≠(1,0) → 0<value P u (e,x) :=
    hg.compact_rim.eventually_forall_of_forall_eventually fun _ hx=>
      edge h (hu _ hx) (h.cone hg (Guard.rim_closure hx)) (hg.nonzero hx.1)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hv⟩ := (hpos.and (hy.filter_mono nhdsWithin_le_nhds)).exists
  have hs {x : Plane} (hx : den P x≠0) : ContDiffAt ℝ 1 (lift P u e) x :=
    (smooth P u hx).add ((sc P).contDiffAt.const_smul e)
  have ha : vertical P (lift P u e (1,0)) := by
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
  rw [←djet P u hz hd.ne'] at hh
  rw [lifted P u hz]
  unfold wedge at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [hh]

theorem excludes (h : Sectorial P) (hd : 0<P.d) {L : ℝ→Base} (h₀ : L 0=P) (h₁ : HasDerivAt L (E P) 0)
    (he : ∃ᶠ t in 𝓝[>] (0:ℝ),FreeWall (L t)) : ∀K,¬Guard P.W K :=
  outward.past (fun _ hg=>out h hd hg) h hd h₀ h₁ he
end Chambers.Sct.Rich