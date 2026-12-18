import SctJump261

/-! The approach to a strong contact can be taken
    entirely in the five-parameter model. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open Chambers.Affine
open Menace
variable {g : Coeff}
def diff (g : Coeff):=g 1/g 4
def total (g : Coeff):=Real.sqrt ((diff g)^2+4*(1+2*g 3)*g 6/g 4)
def b (g : Coeff):=(total g+diff g)/2
def d (g : Coeff):=(total g-diff g)/2
def site (g : Coeff):Site:=((g 3,g 5/(g 4)^2),d g/b g,g 2/((g 4)^2*b g),g 0/(g 4*b g)^2)
theorem sums (w : (Tests.chart (Binest.raw g)).Roots) : b g=w.s ∧ d g=w.r:=by
  have hh : g 4≠0:=w.B_ne
  have h₁ : diff g=w.s-w.r:=by
    unfold diff;apply (div_eq_iff hh).mpr
    rw [mul_comm];exact w.sum
  have h₂ : 4*(1+2*g 3)*g 6/g 4=4*w.s*w.r:=by
    have hp : (1+2*g 3)*g 6=g 4*w.s*w.r:=w.prod
    apply (div_eq_iff hh).mpr;linear_combination 4*hp
  have hs : total g=w.s+w.r:=by
    rw [total,h₁,h₂,show (w.s-w.r)^2+4*w.s*w.r=(w.s+w.r)^2 by ring,Real.sqrt_sq (add_pos w.hs w.hr).le]
  unfold b d;rw [hs,h₁];constructor <;>ring
theorem read (w : (Tests.chart (Binest.raw g)).Roots) : site g=recode w.params:=by
  unfold site;rw [(sums w).1,(sums w).2];rfl
theorem site_cont (w : (Tests.chart (Binest.raw g)).Roots) : ContinuousAt site g:=by
  have hb : g 4≠0:=w.B_ne
  have hs : b g≠0:=(sums w).1.trans_ne w.hs.ne'
  have hc : ContinuousAt b g:=by unfold b total diff;fun_prop (disch:=assumption)
  have hd : ContinuousAt d g:=by unfold d total diff;fun_prop (disch:=assumption)
  have ha (i:Fin 12) : ContinuousAt (fun g:Coeff=>g i) g:=(continuous_apply i).continuousAt
  exact ((ha 3).prodMk ((ha 5).div ((ha 4).pow 2) (pow_ne_zero _ hb))).prodMk
    ((hd.div hc hs).prodMk (((ha 2).div (((ha 4).pow 2).mul hc) (mul_ne_zero (pow_ne_zero _ hb) hs)).prodMk
      ((ha 0).div (((ha 4).mul hc).pow 2) (pow_ne_zero _ (mul_ne_zero hb hs)))))

variable {f : Coeff} (k : Touch f)
def curve (t : ℝ) := Chart.process (k.Q.prepared (-t))
theorem process_at {p : Coeff} (h : Face p) : ContinuousAt Chart.process p :=by
  apply change_contAt (M:=Chart.shear) (v:=Chart.offset) _ _ continuousAt_id (Chart.shear_direct h.mixed).ne'
  · unfold Chart.shear;fun_prop
  have hh (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) p := (continuous_apply i).continuousAt
  exact ((hh 8).sub (((hh 7).mul (hh 11)).div (hh 10) h.mixed)).prodMk (hh 7)
theorem prepared_cont (P : Base) : Continuous (fun t:ℝ=>P.prepared (-t)):=by
  apply continuous_pi;intro i;fin_cases i <;>simp [Base.prepared] <;>fun_prop
theorem curve_cont : ContinuousAt (curve k) k.t :=(process_at k.face).comp (f:=fun t=>k.Q.prepared (-t)) (x:=k.t) (prepared_cont k.Q).continuousAt
theorem sides (w : k.c.Roots) (hb : 0<k.c.B) : Close (reverse f) (recode w.params):=by
  have he : site (curve k k.t)=recode w.params:=read (g:=curve k k.t) w
  have hc:=(site_cont (g:=curve k k.t) w).comp (curve_cont k)
  have ht : Tendsto (site ∘ curve k) (𝓝[>] k.t) (𝓝 (recode w.params)):=by
    rw [←he];exact hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  have hB : ∀ᶠ t in 𝓝[>] k.t,0<curve k t 4 :=
    (((continuous_apply 4).continuousAt.comp (curve_cont k)).eventually_const_lt hb).filter_mono nhdsWithin_le_nhds
  filter_upwards [k.incoming,hB,Ioo_mem_nhdsGT k.time.2] with t hu hB ht
  have hp:=reverse_joins hu.2.2
  rw [←Base.op_shear] at hp
  have hf:=k.v.backFace (t:= -t) (by rw [Touch.Q,Base.op_stop,abs_neg,abs_of_pos (k.time.1.trans ht.1)];exact ht.2)
  have hg:=hp.trans ((k.v.shears (-t)).joined k.Q.detA hp.target_mem)
  have ha:=hg.trans (hf.pushes.joined (Chart.shear_direct hf.mixed) hg.target_mem)
  obtain ⟨z⟩:=hf.positive.pos_roots hB
  change JoinedIn U (reverse f) (F (site (curve k t)))
  rw [read (g:=curve k t) z,F,getP]
  rw [←Binest.make_raw (Chart.processed hf.mixed hf.level)] at ha
  exact ha.trans (Ascend.directed_model (p:=Binest.raw (curve k t)) z (inv_pos.mpr (mul_pos hB z.hs)) ha.target_mem)

def Trouble (f : Coeff):=∃ v a,Frame v a ∧ deep (decode v) ∧ neutral (F v) ∧ Close (reverse f) v
theorem trouble (hb : 0<k.c.B) : Trouble f:=by
  let b:=raw k.c
  obtain ⟨w⟩:=k.range.pos_roots hb
  let s:=w.change.scale
  have hs : 0<s:=inv_pos.mpr (mul_pos hb w.hs)
  have hp:=Ascend.push_model (p:=b) w
  have hm:=(k.sink.scale hs).push hp
  have hy:=Tests.Roots.mot w k.mark
  have hn:=hp.orbital.carry_neutral (scale_neutral hs k.unit)
  have hu:=k.range.indefinite w
  have hv:=demand hu k.index hy hm hn
  have hc : ¬circuit (F (recode w.params)):=by
    intro he
    have hu:=(hp.inverse.orbital.carry_circuit he)
    have he:=scale_circuit (inv_pos.mpr hs) hu
    change circuit (s⁻¹ • s • _) at he
    rw [inv_smul_smul₀ hs.ne'] at he
    exact k.loop_free he
  obtain ⟨a,he,ha,hz⟩:=branch (v:=recode w.params) hu.2.2.1 hy hm.1
  exact ⟨recode w.params,a,⟨hu,by rw [he];exact hm,hc,by rw [he];exact hy,ha,hz⟩,hv,hn,sides k w hb⟩

def Reaches:=∀ f,sizes f 0=(1,1) → Trouble f → Base.negativeAccess f
theorem Reaches.singles (h : Reaches) : SinglesReach:=by
  apply AllTouches.singles
  rintro f ho ⟨k⟩
  exact (k.positive (congrArg Prod.fst ho)).elim id (fun hv=>h f ho (trouble k hv))
end Chambers.Sct.Jump
