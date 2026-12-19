import AscendDuneRillCurrent261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {d:Base} {i:Plane} {B:ℝ}
theorem poly_evol (p:Params) (i:Plane) (d:Base) (hy:y≠0) :
    poly p i (line p d t,y)=floor p i y+t*y^2*(responseG p i d y+t*d.1*(d.2.1-d.1*rate p y)):=by
  have he:Pi (body p (line p d t)) y=Pi p y+t*d.1*rate p y*y^2:=by
    change (1+y)*(p.C*y^2+p.t^2*((1+p.q)*(1-(p.A+t*d.1))*y-p.q*(p.A+t*d.1)))=_
    unfold Pi L rate;field_simp;ring
  unfold poly floor responseG
  dsimp only
  rw [he,Pi_value hy]
  change (p.A+t*d.1-y)*((total p+t*d.2.1-weight i y)*y^2-_) +(H p+t*d.2.2)*y^2=_
  ring
structure Favor (p:Params) (i:Plane) (d:Base):Prop where
  anchor:0<H p∨(0≤H p∧0≤d.2.2∧P p p.A+weight i p.A<total p)
  low:0<floor p i (-1)
  strict:∀y∈Ico (-1:ℝ) p.A,floor p i y=0→0<responseG p i d y
theorem Favor.again (k:Favor p i d) (w:Sun p) (h:Guard p i):
    ∀ᶠt in 𝓝 (0:ℝ),0≤t→Guard (body p (line p d t)) i:=by
  let a:=fun t=>(line p d t).1
  have h₀:a 0=p.A:=by simp [a,read]
  have ha:Continuous a:=(line_reg p d).continuous.fst
  have hh:∀ᶠt in 𝓝 (0:ℝ),∀y∈Icc (-1:ℝ) (p.A+1),0≤t→y≤a t→0≤poly p i (line p d t,y):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    let F:=fun z:Plane=>poly p i (line p d z.1,z.2)
    have hc:ContinuousAt F (0,y):=((poly_smooth p i).continuous.comp
      (((line_reg p d).continuous.comp continuous_fst).prodMk continuous_snd)).continuousAt
    have he:F (0,y)=floor p i y:=by simp [F,poly_base w]
    by_cases hg:p.A<y
    · have hu:ContinuousAt (fun z:Plane=>z.2-a z.1) (0,y):=by fun_prop
      filter_upwards [hu.eventually_mem (Ioi_mem_nhds (show 0<y-a 0 by rwa [h₀,sub_pos]))] with z hz hT hY
      exact ((sub_pos.mp hz).not_ge hY).elim
    have hg:=le_of_not_gt hg
    rcases (h _ ⟨hy.1,hg⟩).eq_or_lt with hf|hf
    swap;exact (hc.eventually_mem (Ioi_mem_nhds (he.trans_gt hf))).mono fun _ hz _ _=>hz.le
    have hn:y≠0:=fun hh=>(floor_zero w).ne (hh ▸ hf)
    rcases hg.eq_or_lt with rfl|hg
    · rcases k.anchor with hH|⟨hH,hD,hb⟩
      · rw [floor_end] at hf;exact ((mul_pos hH (sq_pos_of_pos w.pos)).ne hf).elim
      let W:=fun z:Plane=>((line p d z.1).2.1-weight i z.2)*z.2^2-Pi (body p (line p d z.1)) z.2
      have hW:Continuous W:=by unfold W weight Pi L body frame line read Shelf.form Params.t;dsimp;fun_prop
      have hn:0<W (0,p.A):=by
        unfold W
        rw [line_zero,body_read w,Pi_value w.pos.ne']
        exact sub_pos.mpr (mul_lt_mul_of_pos_right (by change P p p.A<total p-_;linarith only [hb]) (sq_pos_of_pos w.pos))
      filter_upwards [hW.continuousAt.eventually_mem (Ioi_mem_nhds hn)] with z hz ht hv
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hv) hz.le)
        (mul_nonneg (add_nonneg hH (mul_nonneg ht hD)) (sq_nonneg _))
    have hL: -1<y:=lt_of_le_of_ne hy.1 (fun he=>k.low.ne (he.symm ▸ hf))
    let W:=fun z:Plane=>responseG p i d z.2+z.1*d.1*(d.2.1-d.1*rate p z.2)
    have hu:0<W (0,y):=by simp only [W,zero_mul,add_zero];exact k.strict _ ⟨hy.1,hg⟩ hf.symm
    have hW:ContinuousAt W (0,y):=by unfold W responseG rate weight P Rock.L;fun_prop (disch:=positivity)
    filter_upwards [hW.eventually_mem (Ioi_mem_nhds hu),continuousAt_snd.eventually_mem (Ioo_mem_nhds hL hg),
      continuousAt_snd.eventually_ne hn] with z hz hv he ht _
    rw [poly_evol p i d he]
    exact add_nonneg (h _ (Ioo_subset_Icc_self hv)) (mul_nonneg (mul_nonneg ht (sq_nonneg _)) hz.le)
  filter_upwards [hh,ha.continuousAt.eventually_mem (Ioo_mem_nhds (h₀.trans_gt w.pos) (h₀.trans_lt (lt_add_one _)))] with t ht ha hv y hy
  rw [←form_poly (sun w (u:=line p d t) ha.1)]
  exact ht _ ⟨hy.1,hy.2.trans ha.2.le⟩ hv hy.2

end Stream.Rill
end Chambers.Ascend.Dune
