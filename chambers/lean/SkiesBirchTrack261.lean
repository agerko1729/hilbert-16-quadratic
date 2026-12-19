import SkiesBirchInward261
import SkiesBirchGradient261
import AscendValeRoute261
/-! Restricting the deformation from AscendValeRoute261 to the
active four-equilibrium negative-grade range. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale.Birch
open Skies.Median.Haven.Birch (Cool)
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}


open Bautin.Sky (off)
open Bautin.Sky.Press (Gains V stroke bill inward)
open FourCycles.Variation (κ)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}

theorem gain_near (h : Cool p) (hg : Gains p d) :
    ∀ᶠ w in 𝓝 (code p,d),Gains (form w.1) w.2 := by
  let x := (code p,d)
  have ha : 0<x.1.2.1 := h.pos
  have hb : 1+2*x.1.1.1≠0 := h.bank.ne'
  have hr : ContinuousAt (fun w : Patch × Base => V (form w.1)) x := by
    simp only [V,FourCycles.Variation.b₀,FourCycles.Variation.lam,Params.direction,Params.k,Params.t,form]
    fun_prop (disch:=positivity)
  have ho : ContinuousAt (fun w : Patch × Base => off (form w.1)) x := by
    simp only [off,form];fun_prop
  have hc : ContinuousAt (fun w : Patch × Base => κ (form w.1)) x := by
    simp only [κ,Params.R,Params.xNull_eq,Params.t,form];fun_prop (disch:=positivity)
  have he : ContinuousAt (fun w : Patch × Base => stroke (form w.1) w.2) x :=
    continuousAt_snd.fst.div hr.fst (Bautin.Sky.Press.Birch.stem h).ne
  have hh : ContinuousAt (fun w : Patch × Base => bill (form w.1) w.2) x :=
    (he.mul hc).abs.div ho (Bautin.Sky.Press.Birch.top_off h).ne'
  exact (((he.mul hr.snd.fst).add hh).eventually_lt continuousAt_snd.snd.fst hg.1).and
    (((he.mul hr.snd.snd).add hh).eventually_lt continuousAt_snd.snd.snd hg.2)

theorem steer_track (h : Cool p) (hd : Gains p d) (ht : Tangent p d) : Track p (steering d) := by
  have hc : Continuous (steering d) := continuous_iff_continuousAt.mpr fun z=>(forward_reg d z).continuousAt
  have hh := gain_near h hd
  let g := fun z=> (steering d z,drive d (steering d z))
  have hg : Continuous g := by unfold g drive;fun_prop
  have he : g (code p,0)=(code p,d) := by simp [g,steering,drive_eq ht]
  rw [←he] at hh
  refine ⟨start d,hc,?_⟩
  filter_upwards [hg.continuousAt.eventually hh] with w hw
  let z := steering d w
  let u := form z
  let b := drive d z
  have h' : Gains u b := hw
  obtain ⟨r,hr,hb⟩ := exists_between h'.2
  let k : Base := (b.1,b.2.1,r)
  refine ⟨k,⟨h'.1,hr⟩,?_⟩
  let Q := fun t:ℝ => b.2.2-t*d.1*(z.1.2*d.1+d.2.1)
  have hv : r<Q 0 := by simpa [Q] using hb
  have hQ : Continuous Q := by unfold Q;fun_prop
  filter_upwards [(hQ.continuousAt.eventually_mem (Ioi_mem_nhds hv)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hs ht
  have he : (steering d (w.1,w.2+t)).2.2.2=z.2.2.2+t*Q t := by
    simp only [Q,b,drive,z,steering,forward,form];ring
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [k,b,drive,steering,forward,form];ring
  · simp only [k,b,drive,steering,forward,form];linarith
  rw [he];exact add_le_add_right (mul_le_mul_of_nonpos_left hs.le ht.le) _


theorem gust (h:Cool p) {i:ℝ} (hi:0 < i) (hg:Shelf.grade p<0):Gains p (-wind p i):=by
  have ha:=h.pos
  have hp:press p i<0:=div_neg_of_neg_of_pos hg (mul_pos (add_pos zero_lt_one ha) (add_pos ha hi))
  have he:stroke p (-wind p i)=1:=by
    change - -(V p).1/(V p).1=1
    rw [neg_neg,div_self (Bautin.Sky.Press.Birch.stem h).ne]
  have hb:bill p (-wind p i)=0:=by simp [bill,FourCycles.Variation.κ,h.toRest.flat]
  unfold Gains
  rw [he,hb]
  have ht:(-wind p i).2.2=(V p).2.2-press p i*i:=by
    simp only [Prod.snd_neg,wind,Shelf.rate,press];field_simp;ring
  rw [ht]
  exact ⟨by change 1*p.direction.e+0< -(-p.direction.e+press p i);linarith,by linarith [mul_neg_of_neg_of_pos hp hi]⟩
theorem wind_track (h:Cool p) {i:ℝ} (hi:0 < i) (hg:Shelf.grade p<0):Track p (steering (-wind p i)):=
  steer_track h (gust h hi hg) (tangent h i).neg
end Chambers.Ascend.Basin.Vale.Birch